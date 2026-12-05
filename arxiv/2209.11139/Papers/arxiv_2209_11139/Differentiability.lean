module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11139.Continuity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2209_11139.Properties

/-!
# Continuous Differentiability of Fréchet $p$-Means

This module establishes Proposition 2.2 and the explicit derivative formula for
$p \mapsto \nu_p(\mu)$ on open subsets of
$\mathcal{D}_\mu \cap (1, \infty)$ under `HasLocalBoundedDensity` (satisfied automatically by
continuous densities) under standard Lean axioms.

## Main declarations

* `HasLocalBoundedDensity`, `hasLocalBoundedDensity_of_continuousAt`: local Lebesgue-domination
  condition around a point, ensuring finiteness of $\int |x - a|^{p - 2}\,d\mu(x)$ for
  $1 < p \le 2$.
* `hasStrictDerivAt_pMean`: strict differentiability of $p \mapsto \nu_p(\mu)$ with explicit
  derivative $\mathrm{pMeanNumer}\,\mu\,p_0 / ((p_0 - 1) \int |x - \nu_{p_0}|^{p_0 - 2}\,d\mu)$.
* `contDiffOn_pMean`: Proposition 2.2, `ContDiffOn ℝ 1 (pMean μ) U`.

## Source correspondence

`SkewnessJournalARXIV.tex`:
- Section 1.1: `hasStrictDerivAt_pMean`.
- Section 2.1: `contDiffOn_pMean`.

## Formalization notes

See `Papers/arxiv_2209_11139/README.md` (`## Formalization Notes`) for details on the local
bounded-density / $(p - 2)$-moment condition for $1 < p \le 2$ and interior-domain condition in
Proposition 2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2209_11139

/-! ### 3. $C^1$ regularity of $p \mapsto \nu_p$ -/

/-- Pointwise antiderivative identity for $p > 1$ and $a \le b$:
$\bigl((b - x)_+^{p-1} - (a - x)_+^{p-1}\bigr) + \bigl((x - a)_+^{p-1} - (x - b)_+^{p-1}\bigr)
= \int_{t \in (a, b]} (p - 1) |x - t|^{p - 2}\,dt$. -/
private lemma posPart_sub_diff_eq_setIntegral {p a b : ℝ} (hp1 : 1 < p) (hab : a ≤ b) (x : ℝ) :
    ((max (b - x) 0) ^ (p - 1) - (max (a - x) 0) ^ (p - 1)) +
      ((max (x - a) 0) ^ (p - 1) - (max (x - b) 0) ^ (p - 1)) =
      ∫ t in Ioc a b, (p - 1) * |x - t| ^ (p - 2) := by
  have hr : -1 < p - 2 := by linarith
  have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
  have hr_one : p - 2 + 1 = p - 1 := by ring
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
  have hint_right : ∀ u v : ℝ, u ≤ v → x ≤ u →
      IntervalIntegrable (fun t : ℝ ↦ |x - t| ^ (p - 2)) volume u v ∧
        ∫ t in u..v, |x - t| ^ (p - 2) =
          ((v - x) ^ (p - 1) - (u - x) ^ (p - 1)) / (p - 1) := by
    intro u v huv hxu
    have hcongr : EqOn (fun t : ℝ ↦ |x - t| ^ (p - 2))
        (fun t : ℝ ↦ (t - x) ^ (p - 2)) (uIcc u v) := fun t ht ↦ by
      rw [uIcc_of_le huv, mem_Icc] at ht
      dsimp only
      rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    have hi : IntervalIntegrable (fun t : ℝ ↦ (t - x) ^ (p - 2)) volume u v := by
      have := (intervalIntegral.intervalIntegrable_rpow' hr
        (a := u - x) (b := v - x)).comp_sub_right x
      simpa only [sub_add_cancel] using this
    refine ⟨hi.congr (fun t ht ↦ (hcongr (uIoc_subset_uIcc ht)).symm), ?_⟩
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s ^ (p - 2)) x,
      integral_rpow (Or.inl hr), hr_one]
  have hint_left : ∀ u v : ℝ, u ≤ v → v ≤ x →
      IntervalIntegrable (fun t : ℝ ↦ |x - t| ^ (p - 2)) volume u v ∧
        ∫ t in u..v, |x - t| ^ (p - 2) =
          ((x - u) ^ (p - 1) - (x - v) ^ (p - 1)) / (p - 1) := by
    intro u v huv hvx
    have hcongr : EqOn (fun t : ℝ ↦ |x - t| ^ (p - 2))
        (fun t : ℝ ↦ (x - t) ^ (p - 2)) (uIcc u v) := fun t ht ↦ by
      rw [uIcc_of_le huv, mem_Icc] at ht
      dsimp only
      rw [abs_of_nonneg (by linarith [ht.2])]
    have hi : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (p - 2)) volume u v := by
      have := ((intervalIntegral.intervalIntegrable_rpow' hr
        (a := x - v) (b := x - u)).comp_sub_left x).symm
      simpa only [sub_sub_cancel] using this
    refine ⟨hi.congr (fun t ht ↦ (hcongr (uIoc_subset_uIcc ht)).symm), ?_⟩
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ (p - 2)) x,
      integral_rpow (Or.inl hr), hr_one]
  rcases le_or_gt x a with hxa | hax
  · rw [(hint_right a b hab hxa).2, mul_div_cancel₀ _ hp1_ne,
      max_eq_left (by linarith : 0 ≤ b - x), max_eq_left (by linarith : 0 ≤ a - x),
      max_eq_right (by linarith : x - a ≤ 0), max_eq_right (by linarith : x - b ≤ 0),
      Real.zero_rpow hp1_ne]
    ring
  · rcases le_or_gt b x with hbx | hxb
    · rw [(hint_left a b hab hbx).2, mul_div_cancel₀ _ hp1_ne,
        max_eq_right (by linarith : b - x ≤ 0), max_eq_right (by linarith : a - x ≤ 0),
        max_eq_left (by linarith : 0 ≤ x - a), max_eq_left (by linarith : 0 ≤ x - b),
        Real.zero_rpow hp1_ne]
      ring
    · have hi1 := hint_left a x hax.le le_rfl
      have hi2 := hint_right x b hxb.le le_rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1.1 hi2.1, hi1.2, hi2.2]
      rw [sub_self, Real.zero_rpow hp1_ne,
        max_eq_left (by linarith : 0 ≤ b - x), max_eq_right (by linarith : a - x ≤ 0),
        max_eq_left (by linarith : 0 ≤ x - a), max_eq_right (by linarith : x - b ≤ 0),
        Real.zero_rpow hp1_ne]
      field_simp [hp1_ne]
      ring

/-- Local bounded-measure condition around a point $a_0$: $\mu$ is dominated by a constant multiple
of Lebesgue measure on a ball around $a_0$ (satisfied by every density bounded near $a_0$). -/
def HasLocalBoundedDensity (μ : Measure ℝ) (a₀ : ℝ) : Prop :=
  ∃ r > 0, ∃ M ≥ 0, ∀ s : Set ℝ, MeasurableSet s → s ⊆ Metric.ball a₀ r →
    μ s ≤ ENNReal.ofReal M * volume s

/-- Defining characterization of `HasLocalBoundedDensity`. -/
@[simp, grind =]
theorem hasLocalBoundedDensity_iff {μ : Measure ℝ} {a₀ : ℝ} :
    HasLocalBoundedDensity μ a₀ ↔
      ∃ r > 0, ∃ M ≥ 0, ∀ s : Set ℝ, MeasurableSet s → s ⊆ Metric.ball a₀ r →
        μ s ≤ ENNReal.ofReal M * volume s := by
  rfl

/-- Any probability law $\mu = \mathrm{volume}.\mathrm{withDensity}(\mathrm{ofReal} \circ f)$
whose density $f$ is continuous at $a_0$ satisfies `HasLocalBoundedDensity μ a_0`. -/
theorem hasLocalBoundedDensity_of_continuousAt {μ : Measure ℝ} {f : ℝ → ℝ} {a₀ : ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : ContinuousAt f a₀) : HasLocalBoundedDensity μ a₀ := by
  rw [Metric.continuousAt_iff] at hf
  obtain ⟨r, hr, hball⟩ := hf 1 zero_lt_one
  refine ⟨r, hr, |f a₀| + 1, by positivity, fun s hs hsub ↦ ?_⟩
  rw [hμ, withDensity_apply _ hs]
  calc ∫⁻ x in s, ENNReal.ofReal (f x)
      ≤ ∫⁻ _ in s, ENNReal.ofReal (|f a₀| + 1) := by
        refine setLIntegral_mono' hs fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
        have hxb := hball (hsub hx)
        rw [Real.dist_eq] at hxb
        linarith [(abs_lt.mp hxb).2, le_abs_self (f a₀)]
    _ = ENNReal.ofReal (|f a₀| + 1) * volume s := by
        rw [setLIntegral_const, mul_comm]

/-- Integrability and joint continuity of $(q, a) \mapsto \int |x - a|^{q - 2}\,d\mu(x)$ near
$(p_0, a_0)$ when $p_0 > 1$, $p_0 + \varepsilon \in \mathcal{D}_\mu$, and `HasLocalBoundedDensity
μ a_0` holds. -/
private lemma integrable_and_continuousAt_abs_sub_rpow_sub_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {p₀ ε a₀ : ℝ}
    (hp₀1 : 1 < p₀) (hε : 0 < ε) (hp₀ε : p₀ + ε ∈ pMeanDomain μ)
    (hloc : HasLocalBoundedDensity μ a₀) :
    ∃ r₀ > 0, ∃ δ₀ > 0,
      (∀ q ∈ Metric.ball p₀ δ₀, ∀ a ∈ Metric.ball a₀ r₀,
        1 < q ∧ q ∈ pMeanDomain μ ∧
          Integrable (fun x : ℝ ↦ |x - a| ^ (q - 2)) μ ∧
          0 < ∫ x, |x - a| ^ (q - 2) ∂μ) ∧
      ContinuousAt (fun z : ℝ × ℝ ↦ (z.1 - 1) * ∫ x, |x - z.2| ^ (z.1 - 2) ∂μ) (p₀, a₀) := by
  obtain ⟨r_raw, hr_raw, M, hM, hloc_M⟩ := hloc
  set r₀ : ℝ := min (r_raw / 3) (1 / 3)
  have hr₀ : 0 < r₀ := lt_min (by linarith) (by norm_num)
  have hr₀_lt1 : 2 * r₀ < 1 := by
    have : r₀ ≤ 1 / 3 := min_le_right _ _
    linarith
  set δ₀ : ℝ := min ((p₀ - 1) / 2) (ε / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (half_pos hε)
  have hp₀δ₀ : p₀ + δ₀ ∈ pMeanDomain μ := by
    refine mem_pMeanDomain_of_le (by linarith) ?_ hp₀ε
    have : δ₀ ≤ ε / 2 := min_le_right _ _
    linarith
  have hmeas_le_2r : μ.restrict (Metric.ball a₀ (2 * r₀)) ≤
      ENNReal.ofReal M • volume.restrict (Metric.ball a₀ (2 * r₀)) := by
    refine Measure.le_intro fun s hs _ ↦ ?_
    rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    refine hloc_M (s ∩ Metric.ball a₀ (2 * r₀)) (hs.inter Metric.isOpen_ball.measurableSet) ?_
    refine inter_subset_right.trans fun x hx ↦ ?_
    rw [Metric.mem_ball] at hx ⊢
    have : r₀ ≤ r_raw / 3 := min_le_left _ _
    linarith
  have hint_pos : ∀ q ∈ Metric.ball p₀ δ₀, ∀ a ∈ Metric.ball a₀ r₀,
      1 < q ∧ q ∈ pMeanDomain μ ∧
        Integrable (fun x : ℝ ↦ |x - a| ^ (q - 2)) μ ∧
        0 < ∫ x, |x - a| ^ (q - 2) ∂μ := by
    intro q hq a ha
    rw [Metric.mem_ball, Real.dist_eq] at hq
    have hq1 : 1 < q := by
      have : δ₀ ≤ (p₀ - 1) / 2 := min_le_left _ _
      linarith [(abs_lt.mp hq).1]
    have hq_dom : q ∈ pMeanDomain μ :=
      mem_pMeanDomain_of_le hq1.le (by linarith [(abs_lt.mp hq).2]) hp₀δ₀
    have hint : Integrable (fun x : ℝ ↦ |x - a| ^ (q - 2)) μ := by
      have hball_sub : Metric.ball a r₀ ⊆ Metric.ball a₀ (2 * r₀) := fun x hx ↦ by
        rw [Metric.mem_ball] at hx ha ⊢
        linarith [dist_triangle x a a₀]
      rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball a r₀), integrableOn_union]
      constructor
      · have hmeas_a : μ.restrict (Metric.ball a r₀) ≤
            ENNReal.ofReal M • volume.restrict (Metric.ball a r₀) := by
          refine Measure.le_intro fun s hs _ ↦ ?_
          rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
          refine hloc_M (s ∩ Metric.ball a r₀) (hs.inter Metric.isOpen_ball.measurableSet) ?_
          refine inter_subset_right.trans (hball_sub.trans fun x hx ↦ ?_)
          rw [Metric.mem_ball] at hx ⊢
          have : r₀ ≤ r_raw / 3 := min_le_left _ _
          linarith
        have hvol_int : IntegrableOn (fun x : ℝ ↦ |x - a| ^ (q - 2)) (Metric.ball a r₀) volume := by
          rw [Real.ball_eq_Ioo a r₀]
          refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
          refine IntervalIntegrable.trans (b := a) ?_ ?_
          · have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 2)) volume 0 r₀ :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            have h2 : IntervalIntegrable (fun x : ℝ ↦ (a - x) ^ (q - 2)) volume (a - r₀) a := by
              have hc := (h1.comp_sub_left a).symm
              simpa only [sub_zero, sub_sub_cancel] using hc
            refine h2.congr fun x hx ↦ ?_
            rw [uIoc_of_le (by linarith), mem_Ioc] at hx
            rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]
          · have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 2)) volume 0 r₀ :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            have h2 : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (q - 2)) volume a (a + r₀) := by
              have hc := h1.comp_sub_right a
              simpa only [zero_add, add_comm a r₀] using hc
            refine h2.congr fun x hx ↦ ?_
            rw [uIoc_of_le (by linarith), mem_Ioc] at hx
            rw [abs_of_pos (by linarith [hx.1])]
        exact (hvol_int.integrable.smul_measure ENNReal.ofReal_ne_top).mono_measure hmeas_a
      · have hsm : Measurable (fun x : ℝ ↦ |x - a| ^ (q - 2)) := by fun_prop
        refine ((integrable_abs_sub_rpow hq_dom a).const_mul r₀⁻¹).integrableOn.mono'
          hsm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
        rw [mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt] at hx
        have hxt_pos : 0 < |x - a| := lt_of_lt_of_le hr₀ hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hxt_pos.le _)]
        have hpow : |x - a| ^ (q - 2) = |x - a|⁻¹ * |x - a| ^ (q - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hxt_pos, show -1 + (q - 1) = q - 2 by ring]
        rw [hpow]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hr₀ hx) (Real.rpow_nonneg hxt_pos.le _)
    refine ⟨hq1, hq_dom, hint, ?_⟩
    have hsingle : μ {a} = 0 := by
      have hsub : ({a} : Set ℝ) ⊆ Metric.ball a₀ r_raw := fun x hx ↦ by
        rw [mem_singleton_iff.mp hx, Metric.mem_ball]
        rw [Metric.mem_ball] at ha
        have : r₀ ≤ r_raw / 3 := min_le_left _ _
        linarith
      have hle := hloc_M {a} (measurableSet_singleton a) hsub
      rw [Real.volume_singleton, mul_zero, nonpos_iff_eq_zero] at hle
      exact hle
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) hint]
    have hsupp_sub : {a}ᶜ ⊆ Function.support (fun x : ℝ ↦ |x - a| ^ (q - 2)) := fun x hxa ↦ by
      rw [Function.mem_support]
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxa)) _).ne'
    have hac_pos : 0 < μ {a}ᶜ := by
      have hadd := measure_add_measure_compl (measurableSet_singleton a) (μ := μ)
      rw [hsingle, zero_add, measure_univ] at hadd
      rw [hadd]; exact zero_lt_one
    exact lt_of_lt_of_le hac_pos (measure_mono hsupp_sub)
  refine ⟨r₀, hr₀, δ₀, hδ₀, hint_pos, ?_⟩
  refine ContinuousAt.mul (by fun_prop) ?_
  rw [Metric.continuousAt_iff]
  intro η hη
  have hlim_ρ : Tendsto (fun ρ : ℝ ↦ 2 * (M + 1) * (3 * ρ) ^ δ₀ / δ₀) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ρ : ℝ ↦ 2 * (M + 1) * (3 * ρ) ^ δ₀ / δ₀) 0 := by
      refine (continuousAt_const.mul ?_).div_const δ₀
      exact (continuousAt_const.mul continuousAt_id).rpow_const (Or.inr hδ₀.le)
    have htend : Tendsto (fun ρ : ℝ ↦ 2 * (M + 1) * (3 * ρ) ^ δ₀ / δ₀) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero, Real.zero_rpow hδ₀.ne', zero_div] using hc.tendsto
    exact htend.mono_left nhdsWithin_le_nhds
  have hev_ρ := (hlim_ρ.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 4))).and
    (Ioo_mem_nhdsGT (lt_min (by linarith : 0 < r₀ / 4) (by norm_num : (0 : ℝ) < 1 / 6)))
  obtain ⟨ρ, hρ_small, hρ_pos, hρ_ub⟩ := hev_ρ.exists
  have hρ_lt_r₀ : 4 * ρ < r₀ := by
    have : ρ < r₀ / 4 := lt_of_lt_of_le hρ_ub (min_le_left _ _)
    linarith
  have h3ρ_lt1 : 3 * ρ < 1 := by
    have : ρ < 1 / 6 := lt_of_lt_of_le hρ_ub (min_le_right _ _)
    linarith
  set B_in : Set ℝ := Metric.ball a₀ (2 * ρ)
  set B_out : Set ℝ := B_inᶜ
  have hBin_meas : MeasurableSet B_in := Metric.isOpen_ball.measurableSet
  have hBout_meas : MeasurableSet B_out := hBin_meas.compl
  have h_in_bound : ∀ q ∈ Metric.ball p₀ (δ₀ / 2), ∀ a ∈ Metric.ball a₀ ρ,
      |∫ x in B_in, |x - a| ^ (q - 2) ∂μ| < η / 4 := by
    intro q hq a ha
    have hq_ball : q ∈ Metric.ball p₀ δ₀ := Metric.ball_subset_ball (by linarith) hq
    have ha_ball : a ∈ Metric.ball a₀ r₀ := Metric.ball_subset_ball (by linarith) ha
    have hint_qa := (hint_pos q hq_ball a ha_ball).2.2.1
    rw [abs_of_nonneg (setIntegral_nonneg hBin_meas fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    have hsub1 : B_in ⊆ Metric.ball a (3 * ρ) := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ha ⊢
      linarith [dist_triangle x a₀ a, dist_comm a a₀]
    have hsub2 : Metric.ball a (3 * ρ) ⊆ Metric.ball a₀ (2 * r₀) := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ha ⊢
      linarith [dist_triangle x a a₀]
    have hmeas_3ρ : μ.restrict (Metric.ball a (3 * ρ)) ≤
        ENNReal.ofReal M • volume.restrict (Metric.ball a (3 * ρ)) := by
      refine Measure.le_intro fun s hs _ ↦ ?_
      rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
      refine hloc_M (s ∩ Metric.ball a (3 * ρ)) (hs.inter Metric.isOpen_ball.measurableSet) ?_
      refine inter_subset_right.trans (hsub2.trans fun x hx ↦ ?_)
      rw [Metric.mem_ball] at hx ⊢
      have : r₀ ≤ r_raw / 3 := min_le_left _ _
      linarith
    rw [Metric.mem_ball, Real.dist_eq] at hq
    have hq_sub1_ge : δ₀ ≤ q - 1 := by
      have : δ₀ ≤ (p₀ - 1) / 2 := min_le_left _ _
      linarith [(abs_lt.mp hq).1]
    have hvol_3ρ : IntegrableOn (fun x : ℝ ↦ |x - a| ^ (q - 2)) (Metric.ball a (3 * ρ)) volume ∧
        ∫ x in Metric.ball a (3 * ρ), |x - a| ^ (q - 2) =
          2 * (3 * ρ) ^ (q - 1) / (q - 1) := by
      rw [Real.ball_eq_Ioo a (3 * ρ), ← integral_Ioc_eq_integral_Ioo]
      have hiL : IntervalIntegrable (fun x : ℝ ↦ |x - a| ^ (q - 2)) volume (a - 3 * ρ) a := by
        have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 2)) volume 0 (3 * ρ) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h2 : IntervalIntegrable (fun x : ℝ ↦ (a - x) ^ (q - 2)) volume (a - 3 * ρ) a := by
          have hc := (h1.comp_sub_left a).symm
          simpa only [sub_zero, sub_sub_cancel] using hc
        refine h2.congr fun x hx ↦ ?_
        rw [uIoc_of_le (by linarith), mem_Ioc] at hx
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]
      have hiR : IntervalIntegrable (fun x : ℝ ↦ |x - a| ^ (q - 2)) volume a (a + 3 * ρ) := by
        have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 2)) volume 0 (3 * ρ) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h2 : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (q - 2)) volume a (a + 3 * ρ) := by
          have hc := h1.comp_sub_right a
          simpa only [zero_add, add_comm a (3 * ρ)] using hc
        refine h2.congr fun x hx ↦ ?_
        rw [uIoc_of_le (by linarith), mem_Ioc] at hx
        rw [abs_of_pos (by linarith [hx.1])]
      have hint_all := hiL.trans hiR
      refine ⟨IntegrableOn.mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by linarith)).mp hint_all) Ioo_subset_Ioc_self, ?_⟩
      rw [← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
      have hvL : ∫ x in (a - 3 * ρ)..a, |x - a| ^ (q - 2) = (3 * ρ) ^ (q - 1) / (q - 1) := by
        have hcongr : EqOn (fun x : ℝ ↦ |x - a| ^ (q - 2)) (fun x : ℝ ↦ (a - x) ^ (q - 2))
            (uIcc (a - 3 * ρ) a) := fun x hx ↦ by
          rw [uIcc_of_le (by linarith), mem_Icc] at hx
          dsimp only
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (q - 2)) a,
          sub_self, sub_sub_cancel, integral_rpow (Or.inl (by linarith)),
          show q - 2 + 1 = q - 1 by ring, Real.zero_rpow (by linarith), sub_zero]
      have hvR : ∫ x in a..(a + 3 * ρ), |x - a| ^ (q - 2) = (3 * ρ) ^ (q - 1) / (q - 1) := by
        have hcongr : EqOn (fun x : ℝ ↦ |x - a| ^ (q - 2)) (fun x : ℝ ↦ (x - a) ^ (q - 2))
            (uIcc a (a + 3 * ρ)) := fun x hx ↦ by
          rw [uIcc_of_le (by linarith), mem_Icc] at hx
          dsimp only
          rw [abs_of_nonneg (by linarith [hx.1])]
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (q - 2)) a,
          sub_self, add_sub_cancel_left, integral_rpow (Or.inl (by linarith)),
          show q - 2 + 1 = q - 1 by ring, Real.zero_rpow (by linarith), sub_zero]
      rw [hvL, hvR]; ring
    have hstep1 : ∫ x in B_in, |x - a| ^ (q - 2) ∂μ ≤
        ∫ x in Metric.ball a (3 * ρ), |x - a| ^ (q - 2) ∂μ :=
      setIntegral_mono_set hint_qa.integrableOn
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) hsub1.eventuallySubset
    have hstep2 : ∫ x in Metric.ball a (3 * ρ), |x - a| ^ (q - 2) ∂μ ≤
        M * ∫ x in Metric.ball a (3 * ρ), |x - a| ^ (q - 2) := by
      have h1 := integral_mono_measure hmeas_3ρ
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (hvol_3ρ.1.integrable.smul_measure ENNReal.ofReal_ne_top)
      rwa [integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul] at h1
    have hstep3 : M * (2 * (3 * ρ) ^ (q - 1) / (q - 1)) ≤
        2 * (M + 1) * (3 * ρ) ^ δ₀ / δ₀ := by
      have hpow_le : (3 * ρ) ^ (q - 1) ≤ (3 * ρ) ^ δ₀ :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) h3ρ_lt1.le hq_sub1_ge
      have hdiv_le : (3 * ρ) ^ (q - 1) / (q - 1) ≤ (3 * ρ) ^ δ₀ / δ₀ := by
        calc (3 * ρ) ^ (q - 1) / (q - 1)
            ≤ (3 * ρ) ^ δ₀ / (q - 1) :=
              div_le_div_of_nonneg_right hpow_le (by linarith)
          _ ≤ (3 * ρ) ^ δ₀ / δ₀ :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) hδ₀ hq_sub1_ge
      have hpos_rhs : 0 ≤ (3 * ρ) ^ δ₀ / δ₀ := by positivity
      calc M * (2 * (3 * ρ) ^ (q - 1) / (q - 1))
          = 2 * M * ((3 * ρ) ^ (q - 1) / (q - 1)) := by ring
        _ ≤ 2 * M * ((3 * ρ) ^ δ₀ / δ₀) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ ≤ 2 * (M + 1) * ((3 * ρ) ^ δ₀ / δ₀) := by nlinarith
        _ = 2 * (M + 1) * (3 * ρ) ^ δ₀ / δ₀ := by ring
    rw [hvol_3ρ.2] at hstep2
    exact ((hstep1.trans hstep2).trans hstep3).trans_lt hρ_small
  have hc_out : ContinuousAt
      (fun z : ℝ × ℝ ↦ ∫ x in B_out, |x - z.2| ^ (z.1 - 2) ∂μ) (p₀, a₀) := by
    have hp₀δ₀_int := (mem_pMeanDomain_iff.mp hp₀δ₀).2
    have hdom_out : IntegrableOn (fun x : ℝ ↦
        ρ⁻¹ + (ρ⁻¹ * (2 : ℝ) ^ (p₀ + δ₀ - 1)) *
          (|x| ^ (p₀ + δ₀ - 1) + (|a₀| + 1) ^ (p₀ + δ₀ - 1))) B_out μ :=
      ((integrable_const _).add
        ((hp₀δ₀_int.add (integrable_const _)).const_mul _)).integrableOn
    refine continuousAt_of_dominated
      (bound := fun x ↦ ρ⁻¹ + (ρ⁻¹ * (2 : ℝ) ^ (p₀ + δ₀ - 1)) *
        (|x| ^ (p₀ + δ₀ - 1) + (|a₀| + 1) ^ (p₀ + δ₀ - 1))) ?_ ?_ hdom_out ?_
    · exact Eventually.of_forall fun z ↦ (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds p₀ (half_pos hδ₀))
        (Metric.ball_mem_nhds a₀ hρ_pos)] with ⟨q, a⟩ ⟨hq, ha⟩
      filter_upwards [ae_restrict_mem hBout_meas] with x hx
      dsimp only at hq ha ⊢
      have hx_compl : x ∉ Metric.ball a₀ (2 * ρ) := hx
      rw [Metric.mem_ball, not_lt, Real.dist_eq] at hx_compl
      rw [Metric.mem_ball, Real.dist_eq] at ha
      have hxa_ge : ρ ≤ |x - a| := by
        have h1 : |x - a₀| ≤ |x - a| + |a - a₀| := by
          simpa only [sub_add_sub_cancel] using abs_sub_le x a a₀
        linarith
      have hxa_pos : 0 < |x - a| := lt_of_lt_of_le hρ_pos hxa_ge
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hxa_pos.le _)]
      rw [Metric.mem_ball, Real.dist_eq] at hq
      have hq1 : 1 < q := by
        have : δ₀ ≤ (p₀ - 1) / 2 := min_le_left _ _
        linarith [(abs_lt.mp hq).1]
      have hq_le : q ≤ p₀ + δ₀ := by linarith [(abs_lt.mp hq).2]
      have ha_abs : |a| ≤ |a₀| + 1 := by
        have : ρ < 1 := by linarith [h3ρ_lt1]
        linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2, abs_sub_abs_le_abs_sub a a₀]
      have hpow : |x - a| ^ (q - 2) = |x - a|⁻¹ * |x - a| ^ (q - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hxa_pos, show -1 + (q - 1) = q - 2 by ring]
      rw [hpow]
      have hinv_le : |x - a|⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ_pos hxa_ge
      rcases le_or_gt |x - a| 1 with hle1 | hgt1
      · have hr1 : |x - a| ^ (q - 1) ≤ 1 := Real.rpow_le_one hxa_pos.le hle1 (by linarith)
        have hprod : |x - a|⁻¹ * |x - a| ^ (q - 1) ≤ ρ⁻¹ := by
          calc |x - a|⁻¹ * |x - a| ^ (q - 1)
              ≤ ρ⁻¹ * 1 := mul_le_mul hinv_le hr1 (Real.rpow_nonneg hxa_pos.le _)
                (inv_nonneg.mpr hρ_pos.le)
            _ = ρ⁻¹ := mul_one _
        have hnn_rhs : 0 ≤ (ρ⁻¹ * (2 : ℝ) ^ (p₀ + δ₀ - 1)) *
            (|x| ^ (p₀ + δ₀ - 1) + (|a₀| + 1) ^ (p₀ + δ₀ - 1)) := by positivity
        linarith
      · have hr1 : |x - a| ^ (q - 1) ≤ |x - a| ^ (p₀ + δ₀ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
        have hr2 := abs_sub_rpow_le (by linarith : 0 ≤ p₀ + δ₀ - 1) x a
        have hr3 : |a| ^ (p₀ + δ₀ - 1) ≤ (|a₀| + 1) ^ (p₀ + δ₀ - 1) :=
          Real.rpow_le_rpow (abs_nonneg a) ha_abs (by linarith)
        have hprod : |x - a|⁻¹ * |x - a| ^ (q - 1) ≤
            ρ⁻¹ * ((2 : ℝ) ^ (p₀ + δ₀ - 1) *
              (|x| ^ (p₀ + δ₀ - 1) + (|a₀| + 1) ^ (p₀ + δ₀ - 1))) := by
          refine mul_le_mul hinv_le (hr1.trans (hr2.trans ?_))
            (Real.rpow_nonneg hxa_pos.le _) (inv_nonneg.mpr hρ_pos.le)
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two _)
        linarith [inv_pos.mpr hρ_pos, show ρ⁻¹ * ((2 : ℝ) ^ (p₀ + δ₀ - 1) *
          (|x| ^ (p₀ + δ₀ - 1) + (|a₀| + 1) ^ (p₀ + δ₀ - 1))) =
          (ρ⁻¹ * (2 : ℝ) ^ (p₀ + δ₀ - 1)) *
          (|x| ^ (p₀ + δ₀ - 1) + (|a₀| + 1) ^ (p₀ + δ₀ - 1)) by ring]
    · filter_upwards [ae_restrict_mem hBout_meas] with x hx
      have hx_compl : x ∉ Metric.ball a₀ (2 * ρ) := hx
      rw [Metric.mem_ball, not_lt, Real.dist_eq] at hx_compl
      have hne : |x - a₀| ≠ 0 := (lt_of_lt_of_le (by linarith) hx_compl).ne'
      have hf1 : ContinuousAt (fun z : ℝ × ℝ ↦ |x - z.2|) (p₀, a₀) := by fun_prop
      have hf2 : ContinuousAt (fun z : ℝ × ℝ ↦ z.1 - 2) (p₀, a₀) := by fun_prop
      exact hf1.rpow hf2 (Or.inl hne)
  -- Combine Step A and Step B!
  rw [Metric.continuousAt_iff] at hc_out
  obtain ⟨δ_out, hδ_out, hout_close⟩ := hc_out (η / 2) (half_pos hη)
  set r_final : ℝ := min δ_out (min (δ₀ / 2) ρ)
  have hr_final : 0 < r_final := lt_min hδ_out (lt_min (half_pos hδ₀) hρ_pos)
  refine ⟨r_final, hr_final, fun ⟨q, a⟩ hdist ↦ ?_⟩
  have hdist_out : dist (q, a) (p₀, a₀) < δ_out :=
    lt_of_lt_of_le hdist (min_le_left _ _)
  have hq_mem : q ∈ Metric.ball p₀ (δ₀ / 2) := by
    rw [Prod.dist_eq] at hdist
    exact lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
  have ha_mem : a ∈ Metric.ball a₀ ρ := by
    rw [Prod.dist_eq] at hdist
    exact lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hint_qa := (hint_pos q (Metric.ball_subset_ball (by linarith) hq_mem)
    a (Metric.ball_subset_ball (by linarith) ha_mem)).2.2.1
  have hint_0 := (hint_pos p₀ (Metric.mem_ball_self hδ₀) a₀ (Metric.mem_ball_self hr₀)).2.2.1
  have hsplit_qa : ∫ x, |x - a| ^ (q - 2) ∂μ =
      (∫ x in B_in, |x - a| ^ (q - 2) ∂μ) + ∫ x in B_out, |x - a| ^ (q - 2) ∂μ :=
    (integral_add_compl hBin_meas hint_qa).symm
  have hsplit_0 : ∫ x, |x - a₀| ^ (p₀ - 2) ∂μ =
      (∫ x in B_in, |x - a₀| ^ (p₀ - 2) ∂μ) + ∫ x in B_out, |x - a₀| ^ (p₀ - 2) ∂μ :=
    (integral_add_compl hBin_meas hint_0).symm
  have hin_qa := h_in_bound q hq_mem a ha_mem
  have hin_0 := h_in_bound p₀ (Metric.mem_ball_self (half_pos hδ₀)) a₀ (Metric.mem_ball_self hρ_pos)
  have hout := hout_close hdist_out
  dsimp only at hout ⊢
  rw [Real.dist_eq] at hout ⊢
  rw [hsplit_qa, hsplit_0]
  rw [abs_lt] at hin_qa hin_0 hout ⊢
  constructor <;> linarith

/-- Continuous differentiability of $t \mapsto \int |x - t|^{q - 2}\,d\mu(x)$ in $t$ (continuity at
$a_0$ for fixed $q > 1$ in $\mathcal{D}_\mu$, without needing $q + \varepsilon \in \mathcal{D}_\mu$)
and the derivative $\frac{\partial}{\partial a}\Phi_\mu(q, a_0) =
(q - 1) \int |x - a_0|^{q - 2}\,d\mu(x)$. -/
private lemma hasDerivAt_pMeanBalance_right {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q a₀ : ℝ} (hq1 : 1 < q) (hq_dom : q ∈ pMeanDomain μ)
    (hloc : HasLocalBoundedDensity μ a₀) :
    Integrable (fun x : ℝ ↦ |x - a₀| ^ (q - 2)) μ ∧
      0 < ∫ x, |x - a₀| ^ (q - 2) ∂μ ∧
      HasDerivAt (pMeanBalance μ q) ((q - 1) * ∫ x, |x - a₀| ^ (q - 2) ∂μ) a₀ := by
  obtain ⟨r_raw, hr_raw, M, hM, hloc_M⟩ := hloc
  set r₀ : ℝ := min (r_raw / 3) (1 / 3)
  have hr₀ : 0 < r₀ := lt_min (by linarith) (by norm_num)
  have hr₀_lt1 : 3 * (r₀ / 4) < 1 := by
    have : r₀ ≤ 1 / 3 := min_le_right _ _
    linarith
  -- Step 1: Integrability and positivity for every a ∈ ball a₀ r₀
  have hint_a : ∀ a ∈ Metric.ball a₀ r₀,
      Integrable (fun x : ℝ ↦ |x - a| ^ (q - 2)) μ ∧ 0 < ∫ x, |x - a| ^ (q - 2) ∂μ := by
    intro a ha
    have hball_sub : Metric.ball a r₀ ⊆ Metric.ball a₀ (2 * r₀) := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ha ⊢
      linarith [dist_triangle x a a₀]
    have hint : Integrable (fun x : ℝ ↦ |x - a| ^ (q - 2)) μ := by
      rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball a r₀), integrableOn_union]
      constructor
      · have hmeas_a : μ.restrict (Metric.ball a r₀) ≤
            ENNReal.ofReal M • volume.restrict (Metric.ball a r₀) := by
          refine Measure.le_intro fun s hs _ ↦ ?_
          rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
          refine hloc_M (s ∩ Metric.ball a r₀) (hs.inter Metric.isOpen_ball.measurableSet) ?_
          refine inter_subset_right.trans (hball_sub.trans fun x hx ↦ ?_)
          rw [Metric.mem_ball] at hx ⊢
          have : r₀ ≤ r_raw / 3 := min_le_left _ _
          linarith
        have hvol_int : IntegrableOn (fun x : ℝ ↦ |x - a| ^ (q - 2)) (Metric.ball a r₀) volume := by
          rw [Real.ball_eq_Ioo a r₀]
          refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
          refine IntervalIntegrable.trans (b := a) ?_ ?_
          · have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 2)) volume 0 r₀ :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            have h2 : IntervalIntegrable (fun x : ℝ ↦ (a - x) ^ (q - 2)) volume (a - r₀) a := by
              have hc := (h1.comp_sub_left a).symm
              simpa only [sub_zero, sub_sub_cancel] using hc
            refine h2.congr fun x hx ↦ ?_
            rw [uIoc_of_le (by linarith), mem_Ioc] at hx
            rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]
          · have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 2)) volume 0 r₀ :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            have h2 : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (q - 2)) volume a (a + r₀) := by
              have hc := h1.comp_sub_right a
              simpa only [zero_add, add_comm a r₀] using hc
            refine h2.congr fun x hx ↦ ?_
            rw [uIoc_of_le (by linarith), mem_Ioc] at hx
            rw [abs_of_pos (by linarith [hx.1])]
        exact (hvol_int.integrable.smul_measure ENNReal.ofReal_ne_top).mono_measure hmeas_a
      · have hsm : Measurable (fun x : ℝ ↦ |x - a| ^ (q - 2)) := by fun_prop
        refine ((integrable_abs_sub_rpow hq_dom a).const_mul r₀⁻¹).integrableOn.mono'
          hsm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
        rw [mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt] at hx
        have hxt_pos : 0 < |x - a| := lt_of_lt_of_le hr₀ hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hxt_pos.le _)]
        have hpow : |x - a| ^ (q - 2) = |x - a|⁻¹ * |x - a| ^ (q - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hxt_pos, show -1 + (q - 1) = q - 2 by ring]
        rw [hpow]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hr₀ hx) (Real.rpow_nonneg hxt_pos.le _)
    refine ⟨hint, ?_⟩
    have hsingle : μ {a} = 0 := by
      have hsub : ({a} : Set ℝ) ⊆ Metric.ball a₀ r_raw := fun x hx ↦ by
        rw [mem_singleton_iff.mp hx, Metric.mem_ball]
        rw [Metric.mem_ball] at ha
        have : r₀ ≤ r_raw / 3 := min_le_left _ _
        linarith
      have hle := hloc_M {a} (measurableSet_singleton a) hsub
      rw [Real.volume_singleton, mul_zero, nonpos_iff_eq_zero] at hle
      exact hle
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) hint]
    have hsupp_sub : {a}ᶜ ⊆ Function.support (fun x : ℝ ↦ |x - a| ^ (q - 2)) := fun x hxa ↦ by
      rw [Function.mem_support]
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxa)) _).ne'
    have hac_pos : 0 < μ {a}ᶜ := by
      have hadd := measure_add_measure_compl (measurableSet_singleton a) (μ := μ)
      rw [hsingle, zero_add, measure_univ] at hadd
      rw [hadd]; exact zero_lt_one
    exact lt_of_lt_of_le hac_pos (measure_mono hsupp_sub)
  have hint₀ := hint_a a₀ (Metric.mem_ball_self hr₀)
  refine ⟨hint₀.1, hint₀.2, ?_⟩
  -- Step 2: Continuity of t ↦ ∫ x, |x - t|^(q - 2) ∂μ at t = a₀ (3-epsilon proof)
  have hcont_t : ContinuousAt (fun t : ℝ ↦ ∫ x, |x - t| ^ (q - 2) ∂μ) a₀ := by
    rw [Metric.continuousAt_iff]
    intro η hη
    have hlim_ρ : Tendsto (fun ρ : ℝ ↦ 2 * (M + 1) * (3 * ρ) ^ (q - 1) / (q - 1))
        (𝓝[>] 0) (𝓝 0) := by
      have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
      have hc : ContinuousAt (fun ρ : ℝ ↦ 2 * (M + 1) * (3 * ρ) ^ (q - 1) / (q - 1)) 0 := by
        refine (continuousAt_const.mul ?_).div_const (q - 1)
        exact (continuousAt_const.mul continuousAt_id).rpow_const (Or.inr hq1_pos.le)
      have htend : Tendsto (fun ρ : ℝ ↦ 2 * (M + 1) * (3 * ρ) ^ (q - 1) / (q - 1)) (𝓝 0) (𝓝 0) := by
        simpa only [mul_zero, Real.zero_rpow hq1_pos.ne', zero_div] using hc.tendsto
      exact htend.mono_left nhdsWithin_le_nhds
    have hev_ρ := (hlim_ρ.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 4))).and
      (Ioo_mem_nhdsGT (lt_min (by linarith : 0 < r₀ / 4) (by norm_num : (0 : ℝ) < 1 / 6)))
    obtain ⟨ρ, hρ_small, hρ_pos, hρ_ub⟩ := hev_ρ.exists
    have hρ_lt_r₀ : 4 * ρ < r₀ := by
      have : ρ < r₀ / 4 := lt_of_lt_of_le hρ_ub (min_le_left _ _)
      linarith
    set B_in : Set ℝ := Metric.ball a₀ (2 * ρ)
    set B_out : Set ℝ := B_inᶜ
    have hBin_meas : MeasurableSet B_in := Metric.isOpen_ball.measurableSet
    have hBout_meas : MeasurableSet B_out := hBin_meas.compl
    have h_in_bound : ∀ t ∈ Metric.ball a₀ ρ, |∫ x in B_in, |x - t| ^ (q - 2) ∂μ| < η / 4 := by
      intro t ht
      have ht_ball : t ∈ Metric.ball a₀ r₀ := Metric.ball_subset_ball (by linarith) ht
      have hint_qt := (hint_a t ht_ball).1
      rw [abs_of_nonneg (setIntegral_nonneg hBin_meas fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      have hsub1 : B_in ⊆ Metric.ball t (3 * ρ) := fun x hx ↦ by
        rw [Metric.mem_ball] at hx ht ⊢
        linarith [dist_triangle x a₀ t, dist_comm t a₀]
      have hsub2 : Metric.ball t (3 * ρ) ⊆ Metric.ball a₀ (2 * r₀) := fun x hx ↦ by
        rw [Metric.mem_ball] at hx ht ⊢
        linarith [dist_triangle x t a₀]
      have hmeas_3ρ : μ.restrict (Metric.ball t (3 * ρ)) ≤
          ENNReal.ofReal M • volume.restrict (Metric.ball t (3 * ρ)) := by
        refine Measure.le_intro fun s hs _ ↦ ?_
        rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
        refine hloc_M (s ∩ Metric.ball t (3 * ρ)) (hs.inter Metric.isOpen_ball.measurableSet) ?_
        refine inter_subset_right.trans (hsub2.trans fun x hx ↦ ?_)
        rw [Metric.mem_ball] at hx ⊢
        have : r₀ ≤ r_raw / 3 := min_le_left _ _
        linarith
      have hvol_3ρ : IntegrableOn (fun x : ℝ ↦ |x - t| ^ (q - 2)) (Metric.ball t (3 * ρ)) volume ∧
          ∫ x in Metric.ball t (3 * ρ), |x - t| ^ (q - 2) =
            2 * (3 * ρ) ^ (q - 1) / (q - 1) := by
        rw [Real.ball_eq_Ioo t (3 * ρ), ← integral_Ioc_eq_integral_Ioo]
        have hiL : IntervalIntegrable (fun x : ℝ ↦ |x - t| ^ (q - 2)) volume (t - 3 * ρ) t := by
          have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 2)) volume 0 (3 * ρ) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have h2 : IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ (q - 2)) volume (t - 3 * ρ) t := by
            have hc := (h1.comp_sub_left t).symm
            simpa only [sub_zero, sub_sub_cancel] using hc
          refine h2.congr fun x hx ↦ ?_
          rw [uIoc_of_le (by linarith), mem_Ioc] at hx
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]
        have hiR : IntervalIntegrable (fun x : ℝ ↦ |x - t| ^ (q - 2)) volume t (t + 3 * ρ) := by
          have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 2)) volume 0 (3 * ρ) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have h2 : IntervalIntegrable (fun x : ℝ ↦ (x - t) ^ (q - 2)) volume t (t + 3 * ρ) := by
            have hc := h1.comp_sub_right t
            simpa only [zero_add, add_comm t (3 * ρ)] using hc
          refine h2.congr fun x hx ↦ ?_
          rw [uIoc_of_le (by linarith), mem_Ioc] at hx
          rw [abs_of_pos (by linarith [hx.1])]
        have hint_all := hiL.trans hiR
        refine ⟨IntegrableOn.mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by linarith)).mp hint_all) Ioo_subset_Ioc_self, ?_⟩
        rw [← intervalIntegral.integral_of_le (by linarith),
          ← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
        have hvL : ∫ x in (t - 3 * ρ)..t, |x - t| ^ (q - 2) = (3 * ρ) ^ (q - 1) / (q - 1) := by
          have hcongr : EqOn (fun x : ℝ ↦ |x - t| ^ (q - 2)) (fun x : ℝ ↦ (t - x) ^ (q - 2))
              (uIcc (t - 3 * ρ) t) := fun x hx ↦ by
            rw [uIcc_of_le (by linarith), mem_Icc] at hx
            dsimp only
            rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]
          rw [intervalIntegral.integral_congr hcongr,
            intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (q - 2)) t,
            sub_self, sub_sub_cancel, integral_rpow (Or.inl (by linarith)),
            show q - 2 + 1 = q - 1 by ring, Real.zero_rpow (by linarith), sub_zero]
        have hvR : ∫ x in t..(t + 3 * ρ), |x - t| ^ (q - 2) = (3 * ρ) ^ (q - 1) / (q - 1) := by
          have hcongr : EqOn (fun x : ℝ ↦ |x - t| ^ (q - 2)) (fun x : ℝ ↦ (x - t) ^ (q - 2))
              (uIcc t (t + 3 * ρ)) := fun x hx ↦ by
            rw [uIcc_of_le (by linarith), mem_Icc] at hx
            dsimp only
            rw [abs_of_nonneg (by linarith [hx.1])]
          rw [intervalIntegral.integral_congr hcongr,
            intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (q - 2)) t,
            sub_self, add_sub_cancel_left, integral_rpow (Or.inl (by linarith)),
            show q - 2 + 1 = q - 1 by ring, Real.zero_rpow (by linarith), sub_zero]
        rw [hvL, hvR]; ring
      have hstep1 : ∫ x in B_in, |x - t| ^ (q - 2) ∂μ ≤
          ∫ x in Metric.ball t (3 * ρ), |x - t| ^ (q - 2) ∂μ :=
        setIntegral_mono_set hint_qt.integrableOn
          (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) hsub1.eventuallySubset
      have hstep2 : ∫ x in Metric.ball t (3 * ρ), |x - t| ^ (q - 2) ∂μ ≤
          M * ∫ x in Metric.ball t (3 * ρ), |x - t| ^ (q - 2) := by
        have h1 := integral_mono_measure hmeas_3ρ
          (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (hvol_3ρ.1.integrable.smul_measure ENNReal.ofReal_ne_top)
        rwa [integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul] at h1
      have hstep3 : M * (2 * (3 * ρ) ^ (q - 1) / (q - 1)) ≤
          2 * (M + 1) * (3 * ρ) ^ (q - 1) / (q - 1) := by
        have hpos : 0 ≤ (3 * ρ) ^ (q - 1) / (q - 1) := by positivity
        have heq1 : M * (2 * (3 * ρ) ^ (q - 1) / (q - 1)) =
            2 * M * ((3 * ρ) ^ (q - 1) / (q - 1)) := by ring
        have heq2 : 2 * (M + 1) * (3 * ρ) ^ (q - 1) / (q - 1) =
            (2 * M + 2) * ((3 * ρ) ^ (q - 1) / (q - 1)) := by ring
        rw [heq1, heq2]
        nlinarith
      rw [hvol_3ρ.2] at hstep2
      exact ((hstep1.trans hstep2).trans hstep3).trans_lt hρ_small
    have hc_out : ContinuousAt (fun t : ℝ ↦ ∫ x in B_out, |x - t| ^ (q - 2) ∂μ) a₀ := by
      have hdom_out : IntegrableOn (fun x : ℝ ↦
          ρ⁻¹ + (ρ⁻¹ * (2 : ℝ) ^ (q - 1)) *
            (|x| ^ (q - 1) + (|a₀| + 1) ^ (q - 1))) B_out μ :=
        ((integrable_const _).add
          (((mem_pMeanDomain_iff.mp hq_dom).2.add (integrable_const _)).const_mul _)).integrableOn
      refine continuousAt_of_dominated
        (bound := fun x ↦ ρ⁻¹ + (ρ⁻¹ * (2 : ℝ) ^ (q - 1)) *
          (|x| ^ (q - 1) + (|a₀| + 1) ^ (q - 1))) ?_ ?_ hdom_out ?_
      · exact Eventually.of_forall fun t ↦ (by fun_prop : Measurable _).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds a₀ hρ_pos] with t ht
        filter_upwards [ae_restrict_mem hBout_meas] with x hx
        have hx_compl : x ∉ Metric.ball a₀ (2 * ρ) := hx
        rw [Metric.mem_ball, not_lt, Real.dist_eq] at hx_compl
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have hxt_ge : ρ ≤ |x - t| := by
          have h1 : |x - a₀| ≤ |x - t| + |t - a₀| := by
            simpa only [sub_add_sub_cancel] using abs_sub_le x t a₀
          linarith
        have hxt_pos : 0 < |x - t| := lt_of_lt_of_le hρ_pos hxt_ge
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hxt_pos.le _)]
        have ht_abs : |t| ≤ |a₀| + 1 := by
          have : ρ < 1 := by linarith [show ρ < 1 / 6 from lt_of_lt_of_le hρ_ub (min_le_right _ _)]
          linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2, abs_sub_abs_le_abs_sub t a₀]
        have hpow : |x - t| ^ (q - 2) = |x - t|⁻¹ * |x - t| ^ (q - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hxt_pos, show -1 + (q - 1) = q - 2 by ring]
        rw [hpow]
        have hinv_le : |x - t|⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ_pos hxt_ge
        rcases le_or_gt |x - t| 1 with hle1 | hgt1
        · have hr1 : |x - t| ^ (q - 1) ≤ 1 := Real.rpow_le_one hxt_pos.le hle1 (by linarith)
          have hprod : |x - t|⁻¹ * |x - t| ^ (q - 1) ≤ ρ⁻¹ := by
            calc |x - t|⁻¹ * |x - t| ^ (q - 1)
                ≤ ρ⁻¹ * 1 := mul_le_mul hinv_le hr1 (Real.rpow_nonneg hxt_pos.le _)
                  (inv_nonneg.mpr hρ_pos.le)
              _ = ρ⁻¹ := mul_one _
          have hnn_rhs : 0 ≤ (ρ⁻¹ * (2 : ℝ) ^ (q - 1)) *
              (|x| ^ (q - 1) + (|a₀| + 1) ^ (q - 1)) := by positivity
          linarith
        · have h1 := abs_sub_rpow_le (by linarith : 0 ≤ q - 1) x t
          have h2 : |t| ^ (q - 1) ≤ (|a₀| + 1) ^ (q - 1) :=
            Real.rpow_le_rpow (abs_nonneg t) ht_abs (by linarith)
          have hprod : |x - t|⁻¹ * |x - t| ^ (q - 1) ≤
              ρ⁻¹ * ((2 : ℝ) ^ (q - 1) * (|x| ^ (q - 1) + (|a₀| + 1) ^ (q - 1))) := by
            refine mul_le_mul hinv_le (h1.trans ?_) (Real.rpow_nonneg hxt_pos.le _)
              (inv_nonneg.mpr hρ_pos.le)
            exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two _)
          have hρ_inv_nn : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ_pos.le
          linarith [show ρ⁻¹ * ((2 : ℝ) ^ (q - 1) * (|x| ^ (q - 1) + (|a₀| + 1) ^ (q - 1))) =
            (ρ⁻¹ * (2 : ℝ) ^ (q - 1)) * (|x| ^ (q - 1) + (|a₀| + 1) ^ (q - 1)) by ring]
      · filter_upwards [ae_restrict_mem hBout_meas] with x hx
        have hx_compl : x ∉ Metric.ball a₀ (2 * ρ) := hx
        rw [Metric.mem_ball, not_lt, Real.dist_eq] at hx_compl
        have hne : |x - a₀| ≠ 0 := (lt_of_lt_of_le (by linarith) hx_compl).ne'
        exact ((continuousAt_const.sub continuousAt_id).abs).rpow_const (Or.inl hne)
    rw [Metric.continuousAt_iff] at hc_out
    obtain ⟨δ_out, hδ_out, hout_close⟩ := hc_out (η / 2) (half_pos hη)
    refine ⟨min δ_out ρ, lt_min hδ_out hρ_pos, fun t ht ↦ ?_⟩
    have ht_out : dist t a₀ < δ_out := lt_of_lt_of_le ht (min_le_left _ _)
    have ht_mem : t ∈ Metric.ball a₀ ρ := lt_of_lt_of_le ht (min_le_right _ _)
    have hint_qt := (hint_a t (Metric.ball_subset_ball (by linarith) ht_mem)).1
    have hsplit_t : ∫ x, |x - t| ^ (q - 2) ∂μ =
        (∫ x in B_in, |x - t| ^ (q - 2) ∂μ) + ∫ x in B_out, |x - t| ^ (q - 2) ∂μ :=
      (integral_add_compl hBin_meas hint_qt).symm
    have hsplit_0 : ∫ x, |x - a₀| ^ (q - 2) ∂μ =
        (∫ x in B_in, |x - a₀| ^ (q - 2) ∂μ) + ∫ x in B_out, |x - a₀| ^ (q - 2) ∂μ :=
      (integral_add_compl hBin_meas hint₀.1).symm
    have hin_t := h_in_bound t ht_mem
    have hin_0 := h_in_bound a₀ (Metric.mem_ball_self hρ_pos)
    have hout := hout_close ht_out
    rw [Real.dist_eq] at hout ⊢
    rw [hsplit_t, hsplit_0]
    rw [abs_lt] at hin_t hin_0 hout ⊢
    constructor <;> linarith
  -- Step 3: Prove HasDerivAt from difference quotient using posPart_sub_diff_eq_setIntegral + MVT!
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont_mul : ContinuousAt (fun t : ℝ ↦ (q - 1) * ∫ x, |x - t| ^ (q - 2) ∂μ) a₀ :=
    continuousAt_const.mul hcont_t
  rw [Metric.continuousAt_iff] at hcont_mul
  obtain ⟨δ, hδ, hδ_close⟩ := hcont_mul (ε / 2) (half_pos hε)
  refine ⟨min δ r₀, lt_min hδ hr₀, fun h hh_ne hh_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh_dist
  set L := (q - 1) * ∫ x, |x - a₀| ^ (q - 2) ∂μ
  have hbound_diff : ∀ u v : ℝ, u < v → u ∈ Metric.ball a₀ (min δ r₀) →
      v ∈ Metric.ball a₀ (min δ r₀) →
      |(pMeanBalance μ q v - pMeanBalance μ q u) - L * (v - u)| ≤
        (ε / 2) * (v - u) := by
    intro u v huv hu hv
    have hdiff_bal : pMeanBalance μ q v - pMeanBalance μ q u =
        ∫ x, (∫ t in Ioc u v, (q - 1) * |x - t| ^ (q - 2)) ∂μ := by
      rw [pMeanBalance_def, pMeanBalance_def]
      have hL1 := integrable_posPart_sub_left_rpow hq_dom v
      have hL2 := integrable_posPart_sub_left_rpow hq_dom u
      have hR1 := integrable_posPart_sub_rpow hq_dom u
      have hR2 := integrable_posPart_sub_rpow hq_dom v
      have h1 := integral_sub hL1 hL2
      have h2 := integral_sub hR1 hR2
      have h3 := integral_add (hL1.sub hL2) (hR1.sub hR2)
      have heq : (∫ x, (max (v - x) 0) ^ (q - 1) ∂μ - ∫ x, (max (x - v) 0) ^ (q - 1) ∂μ) -
          (∫ x, (max (u - x) 0) ^ (q - 1) ∂μ - ∫ x, (max (x - u) 0) ^ (q - 1) ∂μ) =
          ∫ x, (((max (v - x) 0) ^ (q - 1) - (max (u - x) 0) ^ (q - 1)) +
            ((max (x - u) 0) ^ (q - 1) - (max (x - v) 0) ^ (q - 1))) ∂μ := by
        dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
        linarith
      rw [heq]
      refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
      exact posPart_sub_diff_eq_setIntegral hq1 huv.le x
    have hswap : ∫ x, (∫ t in Ioc u v, (q - 1) * |x - t| ^ (q - 2)) ∂μ =
        ∫ t in Ioc u v, (q - 1) * ∫ x, |x - t| ^ (q - 2) ∂μ := by
      set g : ℝ × ℝ → ℝ := fun p ↦ (q - 1) * |p.1 - p.2| ^ (q - 2)
      have hg_nn : ∀ p : ℝ × ℝ, 0 ≤ g p := fun p ↦
        mul_nonneg (sub_pos.mpr hq1).le (Real.rpow_nonneg (abs_nonneg _) _)
      have hg_meas : Measurable g := by fun_prop
      have hton := lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p))
        (μ := μ) (ν := volume.restrict (Ioc u v)) hg_meas.ennreal_ofReal.aemeasurable
      have hton' := lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p))
        (μ := μ) (ν := volume.restrict (Ioc u v)) hg_meas.ennreal_ofReal.aemeasurable
      have hlt_lhs : ∫⁻ x, ENNReal.ofReal (∫ t in Ioc u v, g (x, t)) ∂μ =
          ∫⁻ x, (∫⁻ t in Ioc u v, ENNReal.ofReal (g (x, t))) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        have hi_x : IntegrableOn (fun t ↦ g (x, t)) (Ioc u v) volume := by
          have h1 : IntervalIntegrable (fun t : ℝ ↦ (q - 1) * |x - t| ^ (q - 2)) volume u v := by
            rcases le_or_gt x u with hxu | hux
            · have hi := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 2)
                (a := u - x) (b := v - x)).comp_sub_right x
              rw [sub_add_cancel, sub_add_cancel] at hi
              exact (hi.const_mul (q - 1)).congr fun t ht ↦ by
                rw [uIoc_of_le huv.le, mem_Ioc] at ht
                rw [abs_sub_comm, abs_of_pos (by linarith [ht.1])]
            · rcases le_or_gt v x with hvx | hxv
              · have hi := ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 2)
                    (a := x - v) (b := x - u)).comp_sub_left x).symm
                rw [sub_sub_cancel, sub_sub_cancel] at hi
                exact (hi.const_mul (q - 1)).congr fun t ht ↦ by
                  rw [uIoc_of_le huv.le, mem_Ioc] at ht
                  rw [abs_of_nonneg (by linarith [ht.2])]
              · have hiL := ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 2)
                    (a := 0) (b := x - u)).comp_sub_left x).symm
                rw [sub_zero, sub_sub_cancel] at hiL
                have hiL' : IntervalIntegrable (fun t : ℝ ↦ (q - 1) * |x - t| ^ (q - 2))
                    volume u x :=
                  (hiL.const_mul (q - 1)).congr fun t ht ↦ by
                    rw [uIoc_of_le hux.le, mem_Ioc] at ht
                    rw [abs_of_nonneg (by linarith [ht.2])]
                have hiR := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 2)
                    (a := 0) (b := v - x)).comp_sub_right x
                rw [zero_add, sub_add_cancel] at hiR
                have hiR' : IntervalIntegrable (fun t : ℝ ↦ (q - 1) * |x - t| ^ (q - 2))
                    volume x v :=
                  (hiR.const_mul (q - 1)).congr fun t ht ↦ by
                    rw [uIoc_of_le hxv.le, mem_Ioc] at ht
                    rw [abs_sub_comm, abs_of_pos (by linarith [ht.1])]
                exact hiL'.trans hiR'
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mp h1
        exact ofReal_integral_eq_lintegral_ofReal hi_x (ae_of_all _ fun t ↦ hg_nn (x, t))
      have hlt_rhs : ∫⁻ t in Ioc u v, ENNReal.ofReal ((q - 1) * ∫ x, |x - t| ^ (q - 2) ∂μ) =
          ∫⁻ t in Ioc u v, (∫⁻ x, ENNReal.ofReal (g (x, t)) ∂μ) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have ht_r₀ : t ∈ Metric.ball a₀ r₀ := by
          rw [Metric.mem_ball, Real.dist_eq] at hu hv ⊢
          have hu_r₀ : |u - a₀| < r₀ := lt_of_lt_of_le hu (min_le_right _ _)
          have hv_r₀ : |v - a₀| < r₀ := lt_of_lt_of_le hv (min_le_right _ _)
          rw [abs_lt] at hu_r₀ hv_r₀ ⊢
          constructor <;> linarith [ht.1, ht.2]
        have hi_t := ((hint_a t ht_r₀).1).const_mul (q - 1)
        rw [← integral_const_mul]
        exact ofReal_integral_eq_lintegral_ofReal hi_t (ae_of_all _ fun x ↦ hg_nn (x, t))
      have h_eq_enn : ∫⁻ x, ENNReal.ofReal (∫ t in Ioc u v, g (x, t)) ∂μ =
          ∫⁻ t in Ioc u v, ENNReal.ofReal ((q - 1) * ∫ x, |x - t| ^ (q - 2) ∂μ) := by
        rw [hlt_lhs, hlt_rhs]
        exact hton.symm.trans hton'
      have h_lhs_eq : ∫ x, (∫ t in Ioc u v, g (x, t)) ∂μ =
          (∫⁻ x, ENNReal.ofReal (∫ t in Ioc u v, g (x, t)) ∂μ).toReal := by
        refine integral_eq_lintegral_of_nonneg_ae ?_ ?_
        · exact Filter.Eventually.of_forall fun x ↦
            setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hg_nn (x, t)
        · have : Measurable (fun x : ℝ ↦
              ((max (v - x) 0) ^ (q - 1) - (max (u - x) 0) ^ (q - 1)) +
                ((max (x - u) 0) ^ (q - 1) - (max (x - v) 0) ^ (q - 1))) := by fun_prop
          refine this.aestronglyMeasurable.congr (ae_of_all μ fun x ↦ ?_)
          exact posPart_sub_diff_eq_setIntegral hq1 huv.le x
      have h_rhs_eq : ∫ t in Ioc u v, (q - 1) * ∫ x, |x - t| ^ (q - 2) ∂μ =
          (∫⁻ t in Ioc u v, ENNReal.ofReal ((q - 1) * ∫ x, |x - t| ^ (q - 2) ∂μ)).toReal := by
        refine integral_eq_lintegral_of_nonneg_ae ?_ ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
          exact mul_nonneg (sub_pos.mpr hq1).le
            (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
        · have hm : Measurable (fun t : ℝ ↦ (∫⁻ x, ENNReal.ofReal (g (x, t)) ∂μ).toReal) :=
            (hg_meas.ennreal_ofReal.lintegral_prod_left' (μ := μ)).ennreal_toReal
          refine hm.aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht_r₀ : t ∈ Metric.ball a₀ r₀ := by
            rw [Metric.mem_ball, Real.dist_eq] at hu hv ⊢
            have hu_r₀ : |u - a₀| < r₀ := lt_of_lt_of_le hu (min_le_right _ _)
            have hv_r₀ : |v - a₀| < r₀ := lt_of_lt_of_le hv (min_le_right _ _)
            rw [abs_lt] at hu_r₀ hv_r₀ ⊢
            constructor <;> linarith [ht.1, ht.2]
          have hi_t := ((hint_a t ht_r₀).1).const_mul (q - 1)
          rw [← integral_const_mul,
            ← ofReal_integral_eq_lintegral_ofReal hi_t (ae_of_all _ fun x ↦ hg_nn (x, t)),
            ENNReal.toReal_ofReal (integral_nonneg fun x ↦ hg_nn (x, t))]
      rw [h_lhs_eq, h_rhs_eq, h_eq_enn]
    rw [hdiff_bal, hswap]
    have hL_eq : L * (v - u) = ∫ _ in Ioc u v, L := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le huv.le, smul_eq_mul, mul_comm]
    rw [hL_eq]
    have h_int_const : IntegrableOn (fun _ : ℝ ↦ L) (Ioc u v) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h_int_t : IntegrableOn (fun t : ℝ ↦ (q - 1) * ∫ x, |x - t| ^ (q - 2) ∂μ)
        (Ioc u v) volume := by
      refine (integrableOn_const (C := |L| + ε / 2) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
      · have hg_meas : Measurable (fun p : ℝ × ℝ ↦ (q - 1) * |p.1 - p.2| ^ (q - 2)) := by
          fun_prop
        have hm : Measurable (fun t : ℝ ↦
            (∫⁻ x, ENNReal.ofReal ((q - 1) * |x - t| ^ (q - 2)) ∂μ).toReal) :=
          (hg_meas.ennreal_ofReal.lintegral_prod_left' (μ := μ)).ennreal_toReal
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_r₀ : t ∈ Metric.ball a₀ r₀ := by
          rw [Metric.mem_ball, Real.dist_eq] at hu hv ⊢
          have hu_r₀ : |u - a₀| < r₀ := lt_of_lt_of_le hu (min_le_right _ _)
          have hv_r₀ : |v - a₀| < r₀ := lt_of_lt_of_le hv (min_le_right _ _)
          rw [abs_lt] at hu_r₀ hv_r₀ ⊢
          constructor <;> linarith [ht.1, ht.2]
        have hi_t := ((hint_a t ht_r₀).1).const_mul (q - 1)
        rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal hi_t
          (ae_of_all _ fun x ↦ mul_nonneg (sub_pos.mpr hq1).le (Real.rpow_nonneg (abs_nonneg _) _)),
          ENNReal.toReal_ofReal (integral_nonneg fun x ↦
            mul_nonneg (sub_pos.mpr hq1).le (Real.rpow_nonneg (abs_nonneg _) _))]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_δ : dist t a₀ < δ := by
          rw [Metric.mem_ball, Real.dist_eq] at hu hv
          have hu_δ : |u - a₀| < δ := lt_of_lt_of_le hu (min_le_left _ _)
          have hv_δ : |v - a₀| < δ := lt_of_lt_of_le hv (min_le_left _ _)
          rw [abs_lt] at hu_δ hv_δ
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        have hclose := hδ_close ht_δ
        rw [Real.dist_eq] at hclose
        rw [Real.norm_eq_abs]
        have habs := abs_sub_abs_le_abs_sub ((q - 1) * ∫ x, |x - t| ^ (q - 2) ∂μ) L
        linarith [(abs_lt.mp hclose).2]
    rw [← integral_sub h_int_t h_int_const]
    have hnorm_le : ‖∫ t in Ioc u v, ((q - 1) * ∫ x, |x - t| ^ (q - 2) ∂μ - L)‖ ≤
        ∫ t in Ioc u v, (ε / 2) := by
      refine norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_δ : dist t a₀ < δ := by
        rw [Metric.mem_ball, Real.dist_eq] at hu hv
        have hu_δ : |u - a₀| < δ := lt_of_lt_of_le hu (min_le_left _ _)
        have hv_δ : |v - a₀| < δ := lt_of_lt_of_le hv (min_le_left _ _)
        rw [abs_lt] at hu_δ hv_δ
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have hclose := hδ_close ht_δ
      rw [Real.dist_eq] at hclose
      rw [Real.norm_eq_abs]
      exact hclose.le
    rw [setIntegral_const, Real.volume_real_Ioc_of_le huv.le, smul_eq_mul, mul_comm] at hnorm_le
    simpa only [Real.norm_eq_abs] using hnorm_le
  have hh0 : h ≠ 0 := by simpa using hh_ne
  rw [smul_eq_mul, Real.dist_eq]
  rcases lt_or_gt_of_ne hh0 with hneg | hpos
  · have hb := hbound_diff (a₀ + h) a₀ (by linarith)
      (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hh_dist)
      (Metric.mem_ball_self (lt_min hδ hr₀))
    have h1 : |h⁻¹ * (pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) - L| =
        |(pMeanBalance μ q a₀ - pMeanBalance μ q (a₀ + h)) - L * (a₀ - (a₀ + h))| / (-h) := by
      have hneg_pos : 0 < -h := neg_pos.mpr hneg
      have hin : h⁻¹ * (pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) - L =
          ((pMeanBalance μ q a₀ - pMeanBalance μ q (a₀ + h)) - L * (a₀ - (a₀ + h))) / (-h) := by
        rw [eq_div_iff hneg_pos.ne']
        calc (h⁻¹ * (pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) - L) * -h
            = -(h * h⁻¹) * (pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) + L * h := by ring
          _ = (pMeanBalance μ q a₀ - pMeanBalance μ q (a₀ + h)) - L * (a₀ - (a₀ + h)) := by
            rw [mul_inv_cancel₀ hh0]; ring
      rw [hin, abs_div, abs_of_pos hneg_pos]
    rw [h1, div_lt_iff₀ (neg_pos.mpr hneg)]
    have hpos_eps : (ε / 2) * (a₀ - (a₀ + h)) < ε * (-h) := by
      have : 0 < -h := neg_pos.mpr hneg
      nlinarith
    exact hb.trans_lt hpos_eps
  · have hb := hbound_diff a₀ (a₀ + h) (by linarith)
      (Metric.mem_ball_self (lt_min hδ hr₀))
      (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hh_dist)
    have h1 : |h⁻¹ * (pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) - L| =
        |(pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) - L * ((a₀ + h) - a₀)| / h := by
      have hin : h⁻¹ * (pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) - L =
          ((pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) - L * ((a₀ + h) - a₀)) / h := by
        rw [eq_div_iff hpos.ne']
        calc (h⁻¹ * (pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) - L) * h
            = (h * h⁻¹) * (pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) - L * h := by ring
          _ = (pMeanBalance μ q (a₀ + h) - pMeanBalance μ q a₀) - L * ((a₀ + h) - a₀) := by
            rw [mul_inv_cancel₀ hh0]; ring
      rw [hin, abs_div, abs_of_pos hpos]
    rw [h1, div_lt_iff₀ hpos]
    have hpos_eps : (ε / 2) * ((a₀ + h) - a₀) < ε * h := by nlinarith
    exact hb.trans_lt hpos_eps

/-- Strict differentiability of $p \mapsto \nu_p(\mu)$ at $p_0 > 1$ whenever
$p_0 + \varepsilon \in \mathcal{D}_\mu$ for some $\varepsilon > 0$ and `HasLocalBoundedDensity μ
(pMean μ p₀)` holds (automatic whenever $\mu$ has a density continuous at $\nu_{p_0}(\mu)$), with
derivative $\frac{\mathrm{pMeanNumer}\,\mu\,p_0}{(p_0 - 1) \int |x - \nu_{p_0}|^{p_0 - 2}\,d\mu}$
and strictly positive denominator. -/
theorem hasStrictDerivAt_pMean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p₀ ε : ℝ} (hp₀1 : 1 < p₀) (hε : 0 < ε) (hp₀ε : p₀ + ε ∈ pMeanDomain μ)
    (hloc : HasLocalBoundedDensity μ (pMean μ p₀)) :
    Integrable (fun x : ℝ ↦ |x - pMean μ p₀| ^ (p₀ - 2)) μ ∧
      0 < ∫ x, |x - pMean μ p₀| ^ (p₀ - 2) ∂μ ∧
      HasStrictDerivAt (pMean μ)
        (pMeanNumer μ p₀ / ((p₀ - 1) * ∫ x, |x - pMean μ p₀| ^ (p₀ - 2) ∂μ)) p₀ := by
  set a₀ := pMean μ p₀
  obtain ⟨r_raw, hr_raw, M, hM, hloc_M⟩ := hloc
  have hloc₀ : HasLocalBoundedDensity μ a₀ := ⟨r_raw, hr_raw, M, hM, hloc_M⟩
  obtain ⟨r₀, hr₀, δ₀, hδ₀, hint_pos, hcont_deriv_a⟩ :=
    integrable_and_continuousAt_abs_sub_rpow_sub_two hp₀1 hε hp₀ε hloc₀
  have hcont_deriv_p := continuousAt_pMeanBalance_deriv_p hp₀1 hε hp₀ε a₀
  have hp₀_ball := Metric.mem_ball_self (x := p₀) hδ₀
  have ha₀_ball := Metric.mem_ball_self (x := a₀) hr₀
  have ⟨_, hp₀_dom, hint₀, hpos₀⟩ := hint_pos p₀ hp₀_ball a₀ ha₀_ball
  refine ⟨hint₀, hpos₀, ?_⟩
  set F : ℝ → ℝ → ℝ := fun q a ↦ pMeanBalance μ q a
  set F₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun q a ↦
    ContinuousLinearMap.toSpanSingleton ℝ
      ((∫ x, (max (a - x) 0) ^ (q - 1) * Real.log (max (a - x) 0) ∂μ) -
        ∫ x, (max (x - a) 0) ^ (q - 1) * Real.log (max (x - a) 0) ∂μ)
  set F₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun q a ↦
    ContinuousLinearMap.toSpanSingleton ℝ ((q - 1) * ∫ x, |x - a| ^ (q - 2) ∂μ)
  have hcont_span : Continuous (ContinuousLinearMap.toSpanSingleton ℝ : ℝ → ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  have hd_F : HasStrictFDerivAt (Function.uncurry F)
      ((↿F₁ (p₀, a₀)).coprod (↿F₂ (p₀, a₀))) (p₀, a₀) := by
    refine hasStrictFDerivAt_uncurry_coprod ?_ ?_ ?_ ?_
    · set δ₁ : ℝ := min δ₀ (min ((p₀ - 1) / 2) (ε / 2))
      have hδ₁ : 0 < δ₁ := lt_min hδ₀ (lt_min (by linarith) (half_pos hε))
      filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds p₀ hδ₁)
        (Metric.ball_mem_nhds a₀ hr₀)] with ⟨q, a⟩ ⟨hq, _⟩
      rw [Metric.mem_ball, Real.dist_eq] at hq
      have hδ₁_p : δ₁ ≤ (p₀ - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ₁_ε : δ₁ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hq1 : 1 < q := by linarith [(abs_lt.mp hq).1]
      have hq_lt : q + ε / 2 ≤ p₀ + ε := by linarith [(abs_lt.mp hq).2]
      have hqε : q + ε / 2 ∈ pMeanDomain μ :=
        mem_pMeanDomain_of_le (by linarith) hq_lt hp₀ε
      exact (hasDerivAt_pMeanBalance_left hq1 (half_pos hε) hqε a).hasFDerivAt
    · set r_safe : ℝ := min r₀ (r_raw / 3)
      have hr_safe : 0 < r_safe := lt_min hr₀ (by linarith)
      filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds p₀ hδ₀)
        (Metric.ball_mem_nhds a₀ hr_safe)] with ⟨q, a⟩ ⟨hq, ha⟩
      have ha_r₀ : a ∈ Metric.ball a₀ r₀ := Metric.ball_subset_ball (min_le_left _ _) ha
      have ⟨hq1, hq_dom, _, _⟩ := hint_pos q hq a ha_r₀
      have hloc_a : HasLocalBoundedDensity μ a := by
        refine ⟨r_raw / 3, by linarith, M, hM, fun s hs hsub ↦ hloc_M s hs (hsub.trans ?_)⟩
        intro x hx
        rw [Metric.mem_ball] at hx ha ⊢
        have : r_safe ≤ r_raw / 3 := min_le_right _ _
        linarith [dist_triangle x a a₀]
      exact (hasDerivAt_pMeanBalance_right hq1 hq_dom hloc_a).2.2.hasFDerivAt
    · exact hcont_span.continuousAt.comp hcont_deriv_p
    · exact hcont_span.continuousAt.comp hcont_deriv_a
  set d : ℝ := (p₀ - 1) * ∫ x, |x - a₀| ^ (p₀ - 2) ∂μ
  have hd_pos : 0 < d := mul_pos (sub_pos.mpr hp₀1) hpos₀
  have hF₂_eq : ↿F₂ (p₀, a₀) = ContinuousLinearMap.toSpanSingleton ℝ d := rfl
  have hF₂_inv : (↿F₂ (p₀, a₀)).IsInvertible := by
    rw [hF₂_eq]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹) ?_ ?_
    · ext
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, smul_eq_mul, one_mul, inv_mul_cancel₀ hd_pos.ne']
    · ext
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, smul_eq_mul, one_mul, mul_inv_cancel₀ hd_pos.ne']
  have hF_deriv_eq : (↿F₁ (p₀, a₀)).coprod (↿F₂ (p₀, a₀)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      ↿F₂ (p₀, a₀) := by ext; simp
  have hF_inv' : ((↿F₁ (p₀, a₀)).coprod (↿F₂ (p₀, a₀)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rwa [hF_deriv_eq]
  set ψ : ℝ → ℝ := hd_F.implicitFunctionOfProdDomain hF_inv'
  have hψ_deriv := hd_F.hasStrictFDerivAt_implicitFunctionOfProdDomain hF_inv'
  have hψ_eq : pMean μ =ᶠ[𝓝 p₀] ψ := by
    have hev_iff := hd_F.eventually_apply_eq_iff_implicitFunctionOfProdDomain hF_inv'
    have hcont_p : ContinuousAt (pMean μ) p₀ := continuousAt_pMean hp₀1 hε hp₀ε
    have hlim_pair : Tendsto (fun q : ℝ ↦ (q, pMean μ q)) (𝓝 p₀) (𝓝 (p₀, a₀)) :=
      tendsto_id.prodMk_nhds hcont_p
    have hev_q_dom : ∀ᶠ q in 𝓝 p₀, 1 < q ∧ q ≤ p₀ + ε := by
      filter_upwards [Ioo_mem_nhds hp₀1 (by linarith : p₀ < p₀ + ε)] with q hq
      exact ⟨hq.1, hq.2.le⟩
    filter_upwards [hlim_pair.eventually hev_iff, hev_q_dom] with q hiff ⟨hq1, hq_le⟩
    have hq_dom : q ∈ pMeanDomain μ := mem_pMeanDomain_of_le hq1.le hq_le hp₀ε
    have hFq : Function.uncurry F (q, pMean μ q) = Function.uncurry F (p₀, a₀) := by
      dsimp only [Function.uncurry, F, a₀]
      rw [pMeanBalance_pMean hq1 hq_dom, pMeanBalance_pMean hp₀1 hp₀_dom]
    exact (hiff.mp hFq).symm
  have hderiv_val :
      ((-((↿F₁ (p₀, a₀)).coprod (↿F₂ (p₀, a₀)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse) ∘L
        ((↿F₁ (p₀, a₀)).coprod (↿F₂ (p₀, a₀)) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 =
      pMeanNumer μ p₀ / ((p₀ - 1) * ∫ x, |x - a₀| ^ (p₀ - 2) ∂μ) := by
    have hF₁_eq : ↿F₁ (p₀, a₀) = ContinuousLinearMap.toSpanSingleton ℝ (-pMeanNumer μ p₀) := by
      rw [show ↿F₁ (p₀, a₀) = F₁ p₀ a₀ from rfl]
      dsimp only [F₁, a₀]
      rw [pMeanNumer_def]
      congr 1
      ring
    have hL1 : ((↿F₁ (p₀, a₀)).coprod (↿F₂ (p₀, a₀)) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) 1 =
        -pMeanNumer μ p₀ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.coprod_apply, map_zero, add_zero, hF₁_eq,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    have h_inv_apply : ∀ y : ℝ,
        ((↿F₁ (p₀, a₀)).coprod (↿F₂ (p₀, a₀)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse y =
          d⁻¹ * y := by
      intro y
      rw [hF_inv'.inverse_apply_eq, hF_deriv_eq, hF₂_eq,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      calc y = y * (d⁻¹ * d) := by rw [inv_mul_cancel₀ hd_pos.ne', mul_one]
        _ = d⁻¹ * y * d := by ring
    rw [ContinuousLinearMap.comp_apply, neg_apply, hL1, h_inv_apply]
    change -(d⁻¹ * -pMeanNumer μ p₀) = pMeanNumer μ p₀ / d
    ring
  have hsd := hψ_deriv.hasStrictDerivAt
  rw [show (-((↿F₁ (p₀, a₀)).coprod (↿F₂ (p₀, a₀)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse ∘L
      ((↿F₁ (p₀, a₀)).coprod (↿F₂ (p₀, a₀)) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 =
      pMeanNumer μ p₀ / ((p₀ - 1) * ∫ x, |x - a₀| ^ (p₀ - 2) ∂μ) from by
    simpa only [ContinuousLinearMap.neg_comp] using hderiv_val] at hsd
  exact hsd.congr_of_eventuallyEq hψ_eq.symm

/-- Continuous differentiability (`ContDiffOn ℝ 1`) of $p \mapsto \nu_p(\mu)$ on
any open subset $U \subseteq (1, \infty)$ on which every point has a higher moment in
$\mathcal{D}_\mu$ and locally bounded density around $\nu_p(\mu)$. -/
theorem contDiffOn_pMean {μ : Measure ℝ} [IsProbabilityMeasure μ] {U : Set ℝ}
    (hU : IsOpen U) (hU1 : U ⊆ Ioi 1)
    (hU_dom : ∀ p ∈ U, ∃ ε > 0, p + ε ∈ pMeanDomain μ)
    (hU_loc : ∀ p ∈ U, HasLocalBoundedDensity μ (pMean μ p)) :
    ContDiffOn ℝ 1 (pMean μ) U := by
  rw [contDiffOn_one_iff_derivWithin hU.uniqueDiffOn]
  constructor
  · intro p hp
    obtain ⟨ε, hε, hpε⟩ := hU_dom p hp
    exact ((hasStrictDerivAt_pMean (hU1 hp) hε hpε (hU_loc p hp)).2.2.hasDerivAt
      |>.differentiableAt).differentiableWithinAt
  · intro p hp
    obtain ⟨ε, hε, hpε⟩ := hU_dom p hp
    have hsd := hasStrictDerivAt_pMean (hU1 hp) hε hpε (hU_loc p hp)
    have hcont_p : ContinuousAt (pMean μ) p := hsd.2.2.hasDerivAt.continuousAt
    have hpair : ContinuousAt (fun q : ℝ ↦ (q, pMean μ q)) p :=
      continuousAt_id.prodMk_nhds hcont_p
    have hcont_num : ContinuousAt (fun q ↦ pMeanNumer μ q) p := by
      have hcomp : (fun q ↦ pMeanNumer μ q) =
          (fun z : ℝ × ℝ ↦
            (∫ x, (max (x - z.2) 0) ^ (z.1 - 1) * Real.log (max (x - z.2) 0) ∂μ) -
              ∫ x, (max (z.2 - x) 0) ^ (z.1 - 1) * Real.log (max (z.2 - x) 0) ∂μ) ∘
            fun q ↦ (q, pMean μ q) := by
        ext q
        exact pMeanNumer_def μ q
      rw [hcomp]
      have hneg : ContinuousAt (fun z : ℝ × ℝ ↦
          (∫ x, (max (x - z.2) 0) ^ (z.1 - 1) * Real.log (max (x - z.2) 0) ∂μ) -
            ∫ x, (max (z.2 - x) 0) ^ (z.1 - 1) * Real.log (max (z.2 - x) 0) ∂μ)
          (p, pMean μ p) := by
        have h1 := (continuousAt_pMeanBalance_deriv_p (hU1 hp) hε hpε (pMean μ p)).fun_neg
        exact h1.congr (Eventually.of_forall fun z ↦ by dsimp only; ring)
      exact ContinuousAt.comp hneg hpair
    have hcont_den : ContinuousAt
        (fun q ↦ (q - 1) * ∫ x, |x - pMean μ q| ^ (q - 2) ∂μ) p := by
      obtain ⟨_, _, _, _, _, hca⟩ :=
        integrable_and_continuousAt_abs_sub_rpow_sub_two (hU1 hp) hε hpε (hU_loc p hp)
      exact ContinuousAt.comp (g := fun z : ℝ × ℝ ↦ (z.1 - 1) * ∫ x, |x - z.2| ^ (z.1 - 2) ∂μ)
        (f := fun q : ℝ ↦ (q, pMean μ q)) hca hpair
    have hden_ne : (p - 1) * ∫ x, |x - pMean μ p| ^ (p - 2) ∂μ ≠ 0 :=
      (mul_pos (sub_pos.mpr (hU1 hp)) hsd.2.1).ne'
    have hcont_ratio : ContinuousAt
        (fun q ↦ pMeanNumer μ q / ((q - 1) * ∫ x, |x - pMean μ q| ^ (q - 2) ∂μ)) p :=
      hcont_num.div hcont_den hden_ne
    have hev_eq : derivWithin (pMean μ) U =ᶠ[𝓝 p]
        fun q ↦ pMeanNumer μ q / ((q - 1) * ∫ x, |x - pMean μ q| ^ (q - 2) ∂μ) := by
      filter_upwards [hU.mem_nhds hp] with q hqU
      obtain ⟨εq, hεq, hqε⟩ := hU_dom q hqU
      rw [derivWithin_of_isOpen hU hqU]
      exact (hasStrictDerivAt_pMean (hU1 hqU) hεq hqε (hU_loc q hqU)).2.2.hasDerivAt.deriv
    exact (hcont_ratio.congr hev_eq.symm).continuousWithinAt

end Papers.arxiv_2209_11139

end

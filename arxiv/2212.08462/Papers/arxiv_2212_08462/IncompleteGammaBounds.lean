module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.AnnealedIdentities
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Incomplete Gamma Bounds and Conditional Edge Probability Estimates

This module formalizes the analytic lemmas from Section 6 of
Avena, Garlaschelli, Hazra, and Lalli (`arXiv:2212.08462`, v3, `RevisedversionOct2024.tex`),
used in the analysis of isolated vertices in $\mathbf{G}_n(\alpha, \varepsilon)$.

## Main declarations

- `lemma_incompleteGamma_bounds`: Jensen bounds for the upper incomplete Gamma function
  $\Gamma(s, x)$ ($s \in (0, 1)$, $x > 0$) via exponential and Gamma random variables.
- `lemma_one_sub_exp_le_rpow`: the bound $1 - \mathrm{e}^{-x} \le x^\alpha$ for
  $\alpha \in [0, 1]$ and $x \ge 0$.
- `integral_pareto_edgeConnProb_eq`: exact decomposition
  $\mathbf{E}[1 - \mathrm{e}^{-x U}] = (1 - \mathrm{e}^{-x}) + x^\alpha \Gamma(1 - \alpha, x)$
  for $U \sim \mathrm{Pareto}(1, \alpha)$ ($\alpha > 0$, $x > 0$).
- `lemma_cond_edge_prob_bounds`, `lemma_cond_edge_prob_equiv`: conditional edge probability
  bounds and small-$\varepsilon$ asymptotic $\Gamma(1 - \alpha) \varepsilon^\alpha w^\alpha$.
- `condEdgeProb`: annealed conditional edge probability $\mathbf{E}[1 - \mathrm{e}^{-x U}]$
  for $U \sim \mathrm{Pareto}(1, \alpha)$, with monotonicity, $[0, 1]$ bounds, and
  incomplete-Gamma comparison estimates.
- `tail_ratio_le_tailErr`: Pareto tail ratio estimate comparing tail expectations to
  $\mathbf{E}[\mathrm{e}^{-\lambda W^\alpha}]$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `RevisedversionOct2024.tex`: Section 6 (`\label{Proof: Th 3}`,
  L1171–1235), Lemmas `\label{lemma:incompletegamma}`, and
  eqs. `\label{cond:degree}`, `\label{asymp}`.

## Formalization notes

None in these Section 6 auxiliary lemmas.
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph Asymptotics Set
open scoped Topology Finset ENNReal NNReal Asymptotics

/-! ### 1. Incomplete Gamma Bounds -/

private lemma upperIncompleteGamma_eq_exp_neg_mul_integral_Ioi_zero
    {s x : ℝ} (hx : 0 < x) :
    Real.upperIncompleteGamma s x =
      Real.exp (-x) * ∫ z in Ioi (0 : ℝ), (z + x) ^ (s - 1) * Real.exp (-z) := by
  rw [Real.upperIncompleteGamma_eq_integral hx.le]
  have hshift :
      ∫ t in Ioi x, t ^ (s - 1) * Real.exp (-t) =
        ∫ z in Ioi (0 : ℝ), (z + x) ^ (s - 1) * Real.exp (-(z + x)) := by
    have hind :
        (Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ (z + x) ^ (s - 1) * Real.exp (-(z + x))) =
          fun z : ℝ ↦ (Ioi x).indicator (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (z + x) := by
      ext z
      by_cases hz : (0 : ℝ) < z
      · have hzx : x < z + x := by linarith
        simp [hz, hzx]
      · have hzx : ¬ x < z + x := fun h ↦ hz (by linarith)
        simp [hz, hzx]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, hind]
    exact (integral_add_right_eq_self
      ((Ioi x).indicator (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t))) x).symm
  rw [hshift, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [show -(z + x) = -x + -z by ring, Real.exp_add]
  ring

private lemma convexOn_inv_Ioi : ConvexOn ℝ (Ioi (0 : ℝ)) (fun u : ℝ ↦ u⁻¹) := by
  simpa only [zpow_neg_one] using convexOn_zpow (𝕜 := ℝ) (-1)

private lemma convexOn_add_rpow_Ici {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hx : 0 < x) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun z : ℝ ↦ (z + x) ^ (s - 1)) := by
  let L : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ x
  have hconc_rpow : ConcaveOn ℝ (Ici (0 : ℝ)) (fun y : ℝ ↦ y ^ (1 - s)) :=
    Real.concaveOn_rpow (sub_nonneg.mpr hs1.le) (by linarith)
  have hconc_shift : ConcaveOn ℝ (Ici (0 : ℝ)) (fun z : ℝ ↦ (z + x) ^ (1 - s)) :=
    (hconc_rpow.comp_affineMap L).subset
      (fun z (hz : 0 ≤ z) ↦ show 0 ≤ z + x by linarith) (convex_Ici 0)
  refine ⟨convex_Ici (0 : ℝ), fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have hz₁x : 0 < z₁ + x := by linarith [Set.mem_Ici.mp hz₁]
  have hz₂x : 0 < z₂ + x := by linarith [Set.mem_Ici.mp hz₂]
  have hzax : 0 < (a • z₁ + b • z₂) + x := by
    have : 0 ≤ a • z₁ + b • z₂ := (convex_Ici (0 : ℝ)) hz₁ hz₂ ha hb hab
    linarith
  have hconc_ineq :
      a * (z₁ + x) ^ (1 - s) + b * (z₂ + x) ^ (1 - s) ≤
        ((a • z₁ + b • z₂) + x) ^ (1 - s) := hconc_shift.2 hz₁ hz₂ ha hb hab
  have hp₁ : 0 < (z₁ + x) ^ (1 - s) := Real.rpow_pos_of_pos hz₁x _
  have hp₂ : 0 < (z₂ + x) ^ (1 - s) := Real.rpow_pos_of_pos hz₂x _
  have hlin_pos : 0 < a * (z₁ + x) ^ (1 - s) + b * (z₂ + x) ^ (1 - s) := by
    rcases (ha.eq_or_lt) with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using hp₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp₁) (mul_nonneg hb hp₂.le)
  have hanti :
      (((a • z₁ + b • z₂) + x) ^ (1 - s))⁻¹ ≤
        (a * (z₁ + x) ^ (1 - s) + b * (z₂ + x) ^ (1 - s))⁻¹ :=
    inv_anti₀ hlin_pos hconc_ineq
  have hconv_inv :
      (a * (z₁ + x) ^ (1 - s) + b * (z₂ + x) ^ (1 - s))⁻¹ ≤
        a * ((z₁ + x) ^ (1 - s))⁻¹ + b * ((z₂ + x) ^ (1 - s))⁻¹ :=
    convexOn_inv_Ioi.2 hp₁ hp₂ ha hb hab
  have hrew : ∀ u : ℝ, 0 ≤ u → (u ^ (1 - s))⁻¹ = u ^ (s - 1) := fun u hu ↦ by
    rw [← Real.rpow_neg hu, neg_sub]
  rw [hrew _ hzax.le] at hanti
  rw [hrew _ hz₁x.le, hrew _ hz₂x.le] at hconv_inv
  simpa only [smul_eq_mul] using hanti.trans hconv_inv

private lemma concaveOn_div_add_rpow_Ici {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hx : 0 < x) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (1 - x * (t + x)⁻¹) ^ (1 - s)) := by
  let L : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ x
  have hconv_inv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (t + x)⁻¹) :=
    (convexOn_inv_Ioi.comp_affineMap L).subset
      (fun t (ht : 0 ≤ t) ↦ show 0 < t + x by linarith) (convex_Ici 0)
  have hconc_aff : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ 1 - x * (t + x)⁻¹) := by
    have hneg : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ -(x * (t + x)⁻¹)) :=
      (hconv_inv.smul hx.le).neg
    have hadd := (concaveOn_const (1 : ℝ) (convex_Ici (0 : ℝ))).add hneg
    refine hadd.congr fun t _ ↦ ?_
    change 1 + -(x * (t + x)⁻¹) = 1 - x * (t + x)⁻¹
    ring
  have hconc_rpow : ConcaveOn ℝ (Ici (0 : ℝ)) (fun y : ℝ ↦ y ^ (1 - s)) :=
    Real.concaveOn_rpow (sub_nonneg.mpr hs1.le) (by linarith)
  refine ⟨convex_Ici (0 : ℝ), fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  have hf_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - x * (t + x)⁻¹ := fun t ht ↦ by
    have htx : 0 < t + x := by linarith
    rw [sub_nonneg, ← mul_inv_cancel₀ htx.ne']
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr htx.le)
  have h1 : 0 ≤ 1 - x * (t₁ + x)⁻¹ := hf_nn t₁ ht₁
  have h2 : 0 ≤ 1 - x * (t₂ + x)⁻¹ := hf_nn t₂ ht₂
  have hlin : 0 ≤ a * (1 - x * (t₁ + x)⁻¹) + b * (1 - x * (t₂ + x)⁻¹) :=
    add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
  have hconc1 :
      a * (1 - x * (t₁ + x)⁻¹) + b * (1 - x * (t₂ + x)⁻¹) ≤
        1 - x * ((a • t₁ + b • t₂) + x)⁻¹ := hconc_aff.2 ht₁ ht₂ ha hb hab
  have hrpow_mono :
      (a * (1 - x * (t₁ + x)⁻¹) + b * (1 - x * (t₂ + x)⁻¹)) ^ (1 - s) ≤
        (1 - x * ((a • t₁ + b • t₂) + x)⁻¹) ^ (1 - s) :=
    Real.rpow_le_rpow hlin hconc1 (sub_nonneg.mpr hs1.le)
  have hrpow_conc :
      a * (1 - x * (t₁ + x)⁻¹) ^ (1 - s) + b * (1 - x * (t₂ + x)⁻¹) ^ (1 - s) ≤
        (a * (1 - x * (t₁ + x)⁻¹) + b * (1 - x * (t₂ + x)⁻¹)) ^ (1 - s) :=
    hconc_rpow.2 h1 h2 ha hb hab
  simpa only [smul_eq_mul] using hrpow_conc.trans hrpow_mono

/-- Jensen bounds for the upper incomplete Gamma function: for `0 < s < 1` and `0 < x`,
$$\mathrm{e}^{-x}(1 + x)^{s - 1} \le \Gamma(s, x) \le \mathrm{e}^{-x} \Gamma(s)
\left(1 + \frac{x}{s}\right)^{s - 1}.$$ -/
lemma lemma_incompleteGamma_bounds {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hx : 0 < x) :
    Real.exp (-x) * (1 + x) ^ (s - 1) ≤ Real.upperIncompleteGamma s x ∧
      Real.upperIncompleteGamma s x ≤ Real.exp (-x) * Real.Gamma s * (1 + x / s) ^ (s - 1) := by
  have hrep := upperIncompleteGamma_eq_exp_neg_mul_integral_Ioi_zero (s := s) hx
  constructor
  · let μ : Measure ℝ := gammaMeasure 1 1
    have : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
    let g : ℝ → ℝ := fun z ↦ (z + x) ^ (s - 1)
    have hint_id : Integrable (fun z : ℝ ↦ z) μ := by
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure
        zero_lt_one zero_lt_one 1
    have hint_g : Integrable g μ := by
      refine (integrable_const (x ^ (s - 1))).mono' ?_ ?_
      · exact ((measurable_id.add_const x).pow_const (s - 1)).aestronglyMeasurable
      · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 1 1] with z hz
        have hgz : 0 ≤ g z := Real.rpow_nonneg (by linarith) _
        rw [Real.norm_of_nonneg hgz]
        exact Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)
    have hcont_g : ContinuousOn g (Ici (0 : ℝ)) := by
      intro z hz
      exact ((continuousAt_id.add continuousAt_const).rpow_const
        (Or.inl (by linarith [Set.mem_Ici.mp hz] : z + x ≠ 0))).continuousWithinAt
    have hmem : ∀ᵐ z ∂μ, z ∈ Ici (0 : ℝ) :=
      (TauCeti.Probability.ae_pos_gammaMeasure 1 1).mono fun _ hz ↦ hz.le
    have hjensen := (convexOn_add_rpow_Ici hs0 hs1 hx).map_integral_le
      hcont_g isClosed_Ici hmem hint_id hint_g
    have hid_val : ∫ z : ℝ, z ∂μ = 1 := by
      rw [TauCeti.Probability.integral_id_gammaMeasure zero_lt_one zero_lt_one, div_one]
    have hg_eq : ∫ z : ℝ, g z ∂μ = ∫ z in Ioi (0 : ℝ), (z + x) ^ (s - 1) * Real.exp (-z) := by
      rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one zero_lt_one]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      simp only [one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul,
        smul_eq_mul, g]
      ring
    rw [hid_val] at hjensen
    rw [hrep, ← hg_eq]
    exact mul_le_mul_of_nonneg_left hjensen (Real.exp_pos _).le
  · let μ : Measure ℝ := gammaMeasure s 1
    have : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hs0 zero_lt_one
    let h : ℝ → ℝ := fun t ↦ (1 - x * (t + x)⁻¹) ^ (1 - s)
    have hint_id : Integrable (fun t : ℝ ↦ t) μ := by
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hs0 zero_lt_one 1
    have hint_h : Integrable h μ := by
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · exact ((measurable_const.sub
          (measurable_const.mul (measurable_id.add_const x).inv)).pow_const
          (1 - s)).aestronglyMeasurable
      · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure s 1] with t ht
        have htx : 0 < t + x := by linarith
        have hsub0 : 0 ≤ 1 - x * (t + x)⁻¹ := by
          rw [sub_nonneg, ← mul_inv_cancel₀ htx.ne']
          exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr htx.le)
        have hsub1 : 1 - x * (t + x)⁻¹ ≤ 1 :=
          sub_le_self _ (mul_nonneg hx.le (inv_nonneg.mpr htx.le))
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hsub0 _)]
        exact Real.rpow_le_one hsub0 hsub1 (by linarith)
    have hcont_h : ContinuousOn h (Ici (0 : ℝ)) := by
      intro t ht
      have htx : t + x ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have hinner : ContinuousAt (fun u : ℝ ↦ 1 - x * (u + x)⁻¹) t :=
        continuousAt_const.sub (continuousAt_const.mul
          ((continuousAt_id.add continuousAt_const).inv₀ htx))
      exact (hinner.rpow_const (Or.inr (by linarith : 0 ≤ 1 - s))).continuousWithinAt
    have hmem : ∀ᵐ t ∂μ, t ∈ Ici (0 : ℝ) :=
      (TauCeti.Probability.ae_pos_gammaMeasure s 1).mono fun _ ht ↦ ht.le
    have hjensen :=
      (concaveOn_div_add_rpow_Ici hs0 hs1 hx).le_map_integral
        hcont_h isClosed_Ici hmem hint_id hint_h
    have hid_val : ∫ t : ℝ, t ∂μ = s := by
      rw [TauCeti.Probability.integral_id_gammaMeasure hs0 zero_lt_one, div_one]
    have hGamma_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs0
    have hh_eq :
        ∫ t : ℝ, h t ∂μ =
          (Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), (t + x) ^ (s - 1) * Real.exp (-t) := by
      rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hs0 zero_lt_one,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have htx : 0 < t + x := by linarith
      have h1 : 1 - x * (t + x)⁻¹ = t / (t + x) := by
        field_simp [htx.ne']; ring
      have hpow : (t / (t + x)) ^ (1 - s) * t ^ (s - 1) = (t + x) ^ (s - 1) := by
        rw [Real.div_rpow ht.le htx.le, div_mul_eq_mul_div,
          ← Real.rpow_add ht, show (1 - s) + (s - 1) = 0 by ring, Real.rpow_zero, one_div,
          ← Real.rpow_neg htx.le, neg_sub]
      simp only [h, h1, one_rpow, one_mul, smul_eq_mul]
      calc (1 / Real.Gamma s * t ^ (s - 1) * Real.exp (-t)) * (t / (t + x)) ^ (1 - s)
          = (Real.Gamma s)⁻¹ * (((t / (t + x)) ^ (1 - s) * t ^ (s - 1)) * Real.exp (-t)) := by
            ring
        _ = (Real.Gamma s)⁻¹ * ((t + x) ^ (s - 1) * Real.exp (-t)) := by rw [hpow]
    have hval_s : (1 - x * (s + x)⁻¹) ^ (1 - s) = (1 + x / s) ^ (s - 1) := by
      have hsx : 0 < s + x := by linarith
      have h1 : 1 - x * (s + x)⁻¹ = s / (s + x) := by field_simp [hsx.ne']; ring
      have h2 : (1 + x / s)⁻¹ = s / (s + x) := by field_simp [hs0.ne', hsx.ne']
      rw [h1, ← h2, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub]
    rw [hid_val, hval_s, hh_eq] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen
      (mul_nonneg (Real.exp_pos (-x)).le hGamma_pos.le)
    calc Real.upperIncompleteGamma s x
        = Real.exp (-x) * Real.Gamma s *
            ((Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), (t + x) ^ (s - 1) * Real.exp (-t)) := by
          rw [hrep]
          have hG0 : Real.Gamma s ≠ 0 := hGamma_pos.ne'
          field_simp [hG0]
      _ ≤ Real.exp (-x) * Real.Gamma s * (1 + x / s) ^ (s - 1) := hmul

/-! ### 2. Exponential-to-Power Bound -/

/-- Exponential-to-power bound: for $\alpha \in [0, 1]$ and $x \ge 0$,
$1 - \mathrm{e}^{-x} \le x^\alpha$. -/
lemma lemma_one_sub_exp_le_rpow {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ x ^ α := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [neg_zero, Real.exp_zero, sub_self]
    exact Real.rpow_nonneg le_rfl _
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hexp : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
      have hrpow : x ≤ x ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hα1
      exact hexp.trans hrpow
    · have hle1 : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
      exact hle1.trans (Real.one_le_rpow hx1.le hα0)

/-! ### 3. Conditional Edge Probability Identity, Bounds, and Asymptotic -/

private lemma integral_Ioi_pareto_tail {α y : ℝ} (hα0 : 0 < α) (hy : 0 < y) :
    ∫ u in Ioi y, α * u ^ (-(α + 1)) = y ^ (-α) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hy]
  have hα_ne : α ≠ 0 := hα0.ne'
  rw [show -(α + 1) + 1 = -α by ring]
  field_simp [hα_ne]

private lemma integral_Ioc_zero_exp_neg {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioc (0 : ℝ) a, Real.exp (-t) = 1 - Real.exp (-a) := by
  have hint := integrableOn_exp_neg_Ioi 0
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := a)) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha))
  rw [Ioc_union_Ioi_eq_Ioi ha, integral_exp_neg_Ioi_zero, integral_exp_neg_Ioi a] at hsplit
  linarith

/-- Exact identity for the Pareto edge-connection expectation: for $\alpha > 0$, $x > 0$, and
$U \sim \mathrm{Pareto}(1, \alpha)$,
$$\mathbf{E}[1 - \mathrm{e}^{-x U}] = (1 - \mathrm{e}^{-x}) + x^\alpha \Gamma(1 - \alpha, x).$$ -/
theorem integral_pareto_edgeConnProb_eq {α x : ℝ} (hα0 : 0 < α) (hx : 0 < x) :
    ∫ u, (1 - Real.exp (-x * u)) ∂(paretoMeasure 1 α) =
      (1 - Real.exp (-x)) + x ^ α * Real.upperIncompleteGamma (1 - α) x := by
  rw [integral_paretoMeasure_one_alpha_eq hα0]
  let ν₁ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let ν₂ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let E : Set (ℝ × ℝ) := {p | p.2 < x * p.1}
  let F : ℝ × ℝ → ℝ := E.indicator fun p ↦ (α * p.1 ^ (-(α + 1))) * Real.exp (-p.2)
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_snd (measurable_const.mul measurable_fst)
  have hF_meas : Measurable F :=
    (((measurable_const.mul (measurable_fst.pow_const _)).mul
      (Real.measurable_exp.comp measurable_snd.neg)).indicator hE_meas)
  have h_int₁ : Integrable (fun u : ℝ ↦ α * u ^ (-(α + 1))) ν₁ :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul α
  have h_int₂ : Integrable (fun t : ℝ ↦ Real.exp (-t)) ν₂ :=
    integrableOn_exp_neg_Ioi 0
  have hF_int : Integrable F (ν₁.prod ν₂) := by
    refine (h_int₁.mul_prod h_int₂).mono' hF_meas.aestronglyMeasurable ?_
    have hae_fst : ∀ᵐ p : ℝ × ℝ ∂(ν₁.prod ν₂), p.1 ∈ Ioi (1 : ℝ) :=
      (Measure.quasiMeasurePreserving_fst (μ := ν₁) (ν := ν₂)).ae
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae_fst] with p hp1
    have hp1_pos : 0 < p.1 := zero_lt_one.trans hp1
    have hnn : 0 ≤ (α * p.1 ^ (-(α + 1))) * Real.exp (-p.2) :=
      mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hp1_pos.le _)) (Real.exp_pos _).le
    dsimp only [F]
    by_cases hpE : p ∈ E
    · simp only [Set.indicator_of_mem hpE, Real.norm_of_nonneg hnn, le_rfl]
    · simp only [Set.indicator_of_notMem hpE, norm_zero, hnn]
  have h_lhs :
      ∫ p, F p ∂(ν₁.prod ν₂) =
        ∫ u in Ioi (1 : ℝ), (1 - Real.exp (-x * u)) * (α * u ^ (-(α + 1))) := by
    rw [integral_prod F hF_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    have hxu : 0 ≤ x * u := mul_nonneg hx.le (zero_lt_one.trans hu).le
    have hind : (fun t : ℝ ↦ F (u, t)) =
        (Iio (x * u)).indicator (fun t ↦ (α * u ^ (-(α + 1))) * Real.exp (-t)) := by
      ext t
      by_cases ht : t < x * u <;> simp [F, E, ht]
    rw [hind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc, integral_Ioc_zero_exp_neg hxu]
    ring
  have h_rhs :
      ∫ p, F p ∂(ν₁.prod ν₂) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (max 1 (t / x)) ^ (-α) := by
    rw [integral_prod_symm F hF_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hm_pos : 0 < max 1 (t / x) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hind : (fun u : ℝ ↦ F (u, t)) =
        (Ioi (t / x)).indicator (fun u ↦ (α * u ^ (-(α + 1))) * Real.exp (-t)) := by
      ext u
      have hiff : t < x * u ↔ t / x < u := (div_lt_iff₀' hx).symm
      by_cases hu : t / x < u <;> simp [F, E, hiff, hu]
    rw [hind, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi]
    have hmul : (∫ u in Ioi (max 1 (t / x)), (α * u ^ (-(α + 1))) * Real.exp (-t)) =
        Real.exp (-t) * ∫ u in Ioi (max 1 (t / x)), α * u ^ (-(α + 1)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [hmul, integral_Ioi_pareto_tail hα0 hm_pos]
  have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * (max 1 (t / x)) ^ (-α)) (Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
    · exact ((Real.measurable_exp.comp measurable_neg).mul
        (((measurable_const.max (measurable_id.div_const x)).pow_const
          (-α)))).aestronglyMeasurable
    · filter_upwards with t
      have hm1 : 1 ≤ max 1 (t / x) := le_max_left _ _
      have hm_le : (max 1 (t / x)) ^ (-α) ≤ 1 := by
        rw [Real.rpow_neg (zero_le_one.trans hm1)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hm1 hα0.le)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (zero_le_one.trans hm1) _))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hm_le
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := x)) measurableSet_Ioi
    (hint_t.mono_set Ioc_subset_Ioi_self) (hint_t.mono_set (Ioi_subset_Ioi hx.le))
  rw [Ioc_union_Ioi_eq_Ioi hx.le] at hsplit
  have hpart1 :
      ∫ t in Ioc (0 : ℝ) x, Real.exp (-t) * (max 1 (t / x)) ^ (-α) = 1 - Real.exp (-x) := by
    have hae : EqOn (fun t : ℝ ↦ Real.exp (-t) * (max 1 (t / x)) ^ (-α))
        (fun t : ℝ ↦ Real.exp (-t)) (Ioc (0 : ℝ) x) := by
      intro t ht
      have hle : t / x ≤ 1 := (div_le_one hx).mpr ht.2
      dsimp only
      rw [max_eq_left hle, Real.one_rpow, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hae, integral_Ioc_zero_exp_neg hx.le]
  have hpart2 :
      ∫ t in Ioi x, Real.exp (-t) * (max 1 (t / x)) ^ (-α) =
        x ^ α * Real.upperIncompleteGamma (1 - α) x := by
    have hae : EqOn (fun t : ℝ ↦ Real.exp (-t) * (max 1 (t / x)) ^ (-α))
        (fun t : ℝ ↦ x ^ α * (t ^ ((1 - α) - 1) * Real.exp (-t))) (Ioi x) := by
      intro t (ht : x < t)
      have ht0 : 0 < t := hx.trans ht
      have hge : 1 ≤ t / x := (one_le_div hx).mpr ht.le
      dsimp only
      rw [max_eq_right hge, Real.rpow_neg (div_nonneg ht0.le hx.le),
        Real.div_rpow ht0.le hx.le, inv_div, div_eq_mul_inv, ← Real.rpow_neg ht0.le,
        show (1 - α) - 1 = -α by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hae, integral_const_mul,
      Real.upperIncompleteGamma_eq_integral hx.le]
  linarith [h_lhs, h_rhs, hsplit, hpart1, hpart2]

/-- Upper and lower bounds on the conditional edge probability: for $\alpha \in (0, 1)$,
$\varepsilon > 0$, and $w \ge 1$,
$$\varepsilon^\alpha w^\alpha \mathrm{e}^{-(1 + \alpha)\varepsilon w} \le
\int \left(1 - \mathrm{e}^{-\varepsilon w u}\right)\,d\mathrm{Pareto}(1, \alpha)(u) \le
\varepsilon^\alpha w^\alpha \left(1 + \Gamma(1 - \alpha)\mathrm{e}^{-\varepsilon w}\right).$$ -/
theorem lemma_cond_edge_prob_bounds {α ε w : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hw : 1 ≤ w) :
    ε ^ α * w ^ α * Real.exp (-(1 + α) * ε * w) ≤
      ∫ u, edgeConnProb ε w u ∂(paretoMeasure 1 α) ∧
    ∫ u, edgeConnProb ε w u ∂(paretoMeasure 1 α) ≤
      ε ^ α * w ^ α * (1 + Real.Gamma (1 - α) * Real.exp (-ε * w)) := by
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hx : 0 < ε * w := mul_pos hε hw0
  have hid : ∫ u, edgeConnProb ε w u ∂(paretoMeasure 1 α) =
      (1 - Real.exp (-(ε * w))) +
        (ε * w) ^ α * Real.upperIncompleteGamma (1 - α) (ε * w) := by
    simpa only [edgeConnProb_apply, neg_mul] using
      integral_pareto_edgeConnProb_eq hα0 hx
  have hx_pow : (ε * w) ^ α = ε ^ α * w ^ α := Real.mul_rpow hε.le hw0.le
  obtain ⟨hlow_ig, hhigh_ig⟩ := lemma_incompleteGamma_bounds (sub_pos.mpr hα1) (by linarith) hx
  rw [hid, hx_pow]
  constructor
  · have h1 : 0 ≤ 1 - Real.exp (-(ε * w)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hexp_pow : Real.exp (-α * (ε * w)) ≤ (1 + ε * w) ^ ((1 - α) - 1) := by
      have h1_le : (1 + ε * w) ^ α ≤ (Real.exp (ε * w)) ^ α :=
        Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp (ε * w)]) hα0.le
      rw [← Real.exp_mul, mul_comm (ε * w) α] at h1_le
      rw [show (1 - α) - 1 = -α by ring, Real.rpow_neg (by linarith),
        show -α * (ε * w) = -(α * (ε * w)) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h1_le
    have hexp_prod :
        Real.exp (-(1 + α) * ε * w) = Real.exp (-(ε * w)) * Real.exp (-α * (ε * w)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ε ^ α * w ^ α * Real.exp (-(1 + α) * ε * w)
        = (ε ^ α * w ^ α) * (Real.exp (-(ε * w)) * Real.exp (-α * (ε * w))) := by rw [hexp_prod]
      _ ≤ (ε ^ α * w ^ α) * (Real.exp (-(ε * w)) * (1 + ε * w) ^ ((1 - α) - 1)) := by
          gcongr
      _ ≤ (ε ^ α * w ^ α) * Real.upperIncompleteGamma (1 - α) (ε * w) := by
          gcongr
      _ ≤ (1 - Real.exp (-(ε * w))) +
            ε ^ α * w ^ α * Real.upperIncompleteGamma (1 - α) (ε * w) := by linarith
  · have h1 : 1 - Real.exp (-(ε * w)) ≤ ε ^ α * w ^ α := by
      rw [← hx_pow]
      exact lemma_one_sub_exp_le_rpow hα0.le hα1.le hx.le
    have h2 : (1 + ε * w / (1 - α)) ^ ((1 - α) - 1) ≤ 1 := by
      rw [show (1 - α) - 1 = -α by ring, Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by
        have : 0 ≤ ε * w / (1 - α) := div_nonneg hx.le (sub_pos.mpr hα1).le
        linarith) hα0.le)
    have hΓ_nn : 0 ≤ Real.Gamma (1 - α) := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
    have h3 : Real.upperIncompleteGamma (1 - α) (ε * w) ≤
        Real.exp (-ε * w) * Real.Gamma (1 - α) := by
      calc Real.upperIncompleteGamma (1 - α) (ε * w)
          ≤ Real.exp (-(ε * w)) * Real.Gamma (1 - α) * (1 + ε * w / (1 - α)) ^ ((1 - α) - 1) :=
            hhigh_ig
        _ ≤ Real.exp (-(ε * w)) * Real.Gamma (1 - α) * 1 :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos _).le hΓ_nn)
        _ = Real.exp (-ε * w) * Real.Gamma (1 - α) := by rw [mul_one, neg_mul]
    calc (1 - Real.exp (-(ε * w))) + ε ^ α * w ^ α * Real.upperIncompleteGamma (1 - α) (ε * w)
        ≤ ε ^ α * w ^ α + ε ^ α * w ^ α * (Real.exp (-ε * w) * Real.Gamma (1 - α)) := by
          gcongr
      _ = ε ^ α * w ^ α * (1 + Real.Gamma (1 - α) * Real.exp (-ε * w)) := by ring

/-- Small-$\varepsilon$ asymptotic equivalence for the conditional edge probability: for fixed
$\alpha \in (0, 1)$ and $w \ge 1$,
$\int (1 - \mathrm{e}^{-\varepsilon w u})\,d\mathrm{Pareto}(1, \alpha)(u) \sim
\Gamma(1 - \alpha) \varepsilon^\alpha w^\alpha$ as $\varepsilon \to 0^+$. -/
theorem lemma_cond_edge_prob_equiv {α w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw : 1 ≤ w) :
    (fun ε : ℝ ↦ ∫ u, edgeConnProb ε w u ∂(paretoMeasure 1 α)) ~[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.Gamma (1 - α) * ε ^ α * w ^ α) := by
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hrhs_ne : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.Gamma (1 - α) * ε ^ α * w ^ α ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_ne_zero (mul_ne_zero hΓ_pos.ne' (Real.rpow_pos_of_pos hε α).ne')
      (Real.rpow_pos_of_pos hw0 α).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hrhs_ne]
  have hrew : (fun ε : ℝ ↦
        (∫ u, edgeConnProb ε w u ∂(paretoMeasure 1 α)) /
          (Real.Gamma (1 - α) * ε ^ α * w ^ α)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦
        (1 - Real.exp (-(ε * w))) / (Real.Gamma (1 - α) * ε ^ α * w ^ α) +
          Real.upperIncompleteGamma (1 - α) (ε * w) / Real.Gamma (1 - α)) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hid : ∫ u, edgeConnProb ε w u ∂(paretoMeasure 1 α) =
        (1 - Real.exp (-(ε * w))) +
          ε ^ α * w ^ α * Real.upperIncompleteGamma (1 - α) (ε * w) := by
      have h0 := integral_pareto_edgeConnProb_eq hα0 (mul_pos hε hw0)
      rw [Real.mul_rpow hε.le hw0.le] at h0
      simpa only [edgeConnProb_apply, neg_mul] using h0
    rw [hid]
    have hεα : ε ^ α ≠ 0 := (Real.rpow_pos_of_pos hε α).ne'
    have hwα : w ^ α ≠ 0 := (Real.rpow_pos_of_pos hw0 α).ne'
    field_simp [hΓ_pos.ne', hεα, hwα]
  refine Tendsto.congr' hrew.symm ?_
  have hterm1 : Tendsto
      (fun ε : ℝ ↦ (1 - Real.exp (-(ε * w))) / (Real.Gamma (1 - α) * ε ^ α * w ^ α))
      (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun ε : ℝ ↦ (w ^ (1 - α) / Real.Gamma (1 - α)) * ε ^ (1 - α))
        (𝓝[>] 0) (𝓝 0) := by
      have hr : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 - α))) :=
        (Real.continuousAt_rpow_const 0 (1 - α)
          (Or.inr (sub_nonneg.mpr hα1.le))).tendsto.mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow (sub_pos.mpr hα1).ne'] at hr
      simpa only [mul_zero] using hr.const_mul (w ^ (1 - α) / Real.Gamma (1 - α))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hnum : 0 ≤ 1 - Real.exp (-(ε * w)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have hden : 0 ≤ Real.Gamma (1 - α) * ε ^ α * w ^ α :=
        mul_nonneg (mul_nonneg hΓ_pos.le (Real.rpow_nonneg hε.le _)) (Real.rpow_nonneg hw0.le _)
      exact div_nonneg hnum hden
    · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hnum : 1 - Real.exp (-(ε * w)) ≤ ε * w := by linarith [Real.add_one_le_exp (-(ε * w))]
      have hden : 0 < Real.Gamma (1 - α) * ε ^ α * w ^ α :=
        mul_pos (mul_pos hΓ_pos (Real.rpow_pos_of_pos hε _)) (Real.rpow_pos_of_pos hw0 _)
      have hdiv : (ε * w) / (Real.Gamma (1 - α) * ε ^ α * w ^ α) =
          (w ^ (1 - α) / Real.Gamma (1 - α)) * ε ^ (1 - α) := by
        have hε_eq : ε / ε ^ α = ε ^ (1 - α) := by
          calc ε / ε ^ α = ε ^ (1 : ℝ) * ε ^ (-α) := by
                rw [Real.rpow_one, Real.rpow_neg hε.le, div_eq_mul_inv]
            _ = ε ^ (1 - α) := by rw [← Real.rpow_add hε, sub_eq_add_neg]
        have hw_eq : w / w ^ α = w ^ (1 - α) := by
          calc w / w ^ α = w ^ (1 : ℝ) * w ^ (-α) := by
                rw [Real.rpow_one, Real.rpow_neg hw0.le, div_eq_mul_inv]
            _ = w ^ (1 - α) := by rw [← Real.rpow_add hw0, sub_eq_add_neg]
        calc (ε * w) / (Real.Gamma (1 - α) * ε ^ α * w ^ α)
            = ((w / w ^ α) / Real.Gamma (1 - α)) * (ε / ε ^ α) := by ring
          _ = (w ^ (1 - α) / Real.Gamma (1 - α)) * ε ^ (1 - α) := by rw [hw_eq, hε_eq]
      exact (div_le_div_of_nonneg_right hnum hden.le).trans_eq hdiv
  have hterm2 : Tendsto
      (fun ε : ℝ ↦ Real.upperIncompleteGamma (1 - α) (ε * w) / Real.Gamma (1 - α))
      (𝓝[>] 0) (𝓝 1) := by
    have hmul : Tendsto (fun ε : ℝ ↦ ε * w) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, zero_mul] using
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.mul_const w
    have hig : Tendsto (fun ε : ℝ ↦ Real.upperIncompleteGamma (1 - α) (ε * w))
        (𝓝[>] 0) (𝓝 (Real.Gamma (1 - α))) := by
      have hc := (Real.continuous_upperIncompleteGamma (sub_pos.mpr hα1)).continuousAt.tendsto.comp
        hmul
      rwa [Real.upperIncompleteGamma_zero_right (sub_pos.mpr hα1)] at hc
    simpa only [div_self hΓ_pos.ne'] using hig.div_const (Real.Gamma (1 - α))
  simpa only [zero_add] using hterm1.add hterm2

/-! ### 4. Conditional Edge-Probability Helpers and Pareto Tail Bounds -/

/-- Annealed edge probability `E[1 - exp(-x U)]` for `U ~ Pareto(1, α)`. -/
noncomputable def condEdgeProb (α x : ℝ) : ℝ :=
  ∫ u, edgeConnProb x 1 u ∂(paretoMeasure 1 α)

/-- Unfolding lemma for `condEdgeProb`. -/
theorem condEdgeProb_def (α x : ℝ) :
    condEdgeProb α x = ∫ u, edgeConnProb x 1 u ∂(paretoMeasure 1 α) := by rfl

lemma condEdgeProb_eq (α x : ℝ) :
    condEdgeProb α x = ∫ u, (1 - Real.exp (-x * u)) ∂(paretoMeasure 1 α) := by
  simp only [condEdgeProb, edgeConnProb_apply, mul_one]

lemma condEdgeProb_eq_one_sub {α ε w : ℝ} (hα0 : 0 < α) (hε : 0 ≤ ε) (hw : 0 ≤ w) :
    ∫ u, Real.exp (-ε * w * u) ∂(paretoMeasure 1 α) = 1 - condEdgeProb α (ε * w) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hint : Integrable (fun u : ℝ ↦ Real.exp (-ε * w * u)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hprod : 0 ≤ ε * w * u := mul_nonneg (mul_nonneg hε hw) (zero_le_one.trans hu)
    linarith
  have hrew : (fun u : ℝ ↦ edgeConnProb (ε * w) 1 u) =
      fun u : ℝ ↦ 1 - Real.exp (-ε * w * u) := by
    ext u; simp only [edgeConnProb_apply, mul_one]; ring_nf
  rw [condEdgeProb, hrew, integral_sub (integrable_const (1 : ℝ)) hint, integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  ring

lemma condEdgeProb_mem_Icc {α x : ℝ} (hα0 : 0 < α) (hx : 0 ≤ x) :
    0 ≤ condEdgeProb α x ∧ condEdgeProb α x ≤ 1 := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hint : Integrable (fun u : ℝ ↦ 1 - Real.exp (-x * u)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with u hu
    have hxu : 0 ≤ x * u := mul_nonneg hx (zero_le_one.trans hu)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    linarith [Real.exp_pos (-x * u)]
  rw [condEdgeProb_eq]
  refine ⟨integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with u hu
    have hxu : 0 ≤ x * u := mul_nonneg hx (zero_le_one.trans hu)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  · calc ∫ u, (1 - Real.exp (-x * u)) ∂μ
        ≤ ∫ _u, (1 : ℝ) ∂μ := integral_mono_ae hint (integrable_const (1 : ℝ))
          (ae_of_all _ fun u ↦ by linarith [Real.exp_pos (-x * u)])
      _ = 1 := by simp

lemma condEdgeProb_mono_nonneg {α x y : ℝ} (hα0 : 0 < α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    condEdgeProb α x ≤ condEdgeProb α y := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hint : ∀ z : ℝ, 0 ≤ z → Integrable (fun u : ℝ ↦ 1 - Real.exp (-z * u)) μ := fun z hz ↦ by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with u hu
    have hzu : 0 ≤ z * u := mul_nonneg hz (zero_le_one.trans hu)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    linarith [Real.exp_pos (-z * u)]
  rw [condEdgeProb_eq, condEdgeProb_eq]
  refine integral_mono_ae (hint x hx) (hint y (hx.trans hxy)) ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with u hu
  have hexp : Real.exp (-y * u) ≤ Real.exp (-x * u) :=
    Real.exp_le_exp.mpr (by nlinarith [zero_le_one.trans hu])
  linarith

lemma condEdgeProb_sub_gamma_bounds {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    -x / (1 - α) ≤ condEdgeProb α x - Real.Gamma (1 - α) * x ^ α ∧
      condEdgeProb α x - Real.Gamma (1 - α) * x ^ α ≤ x := by
  have hid := integral_pareto_edgeConnProb_eq hα0 hx
  rw [← condEdgeProb_eq, Real.upperIncompleteGamma_eq_gamma_sub (sub_pos.mpr hα1) x] at hid
  have hlow_int : 0 ≤ TauCeti.lowerIncompleteGamma (1 - α) x ∧
      TauCeti.lowerIncompleteGamma (1 - α) x ≤ x ^ (1 - α) / (1 - α) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le, show (1 - α - 1 : ℝ) = -α by ring]
    have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) volume 0 x :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)
    have hint_kern : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α) * Real.exp (-t)) volume 0 x :=
      hint_pow.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn
    refine ⟨intervalIntegral.integral_nonneg hx.le fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.exp_pos _).le, ?_⟩
    have hle : ∫ t in (0 : ℝ)..x, t ^ (-α) * Real.exp (-t) ≤ ∫ t in (0 : ℝ)..x, t ^ (-α) := by
      refine intervalIntegral.integral_mono_on hx.le hint_kern hint_pow fun t ht ↦ ?_
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
        (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
    have hint_val : ∫ t in (0 : ℝ)..x, t ^ (-α) = x ^ (1 - α) / (1 - α) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < -α)),
        Real.zero_rpow (by linarith : -α + 1 ≠ 0), sub_zero, show -α + 1 = 1 - α by ring]
    exact hle.trans_eq hint_val
  have hpow_mul : x ^ α * (x ^ (1 - α) / (1 - α)) = x / (1 - α) := by
    rw [mul_div_assoc', ← Real.rpow_add hx, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hexp_le : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have hexp_ge : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hxα_nn : 0 ≤ x ^ α := Real.rpow_nonneg hx.le _
  have hdiff : condEdgeProb α x - Real.Gamma (1 - α) * x ^ α =
      (1 - Real.exp (-x)) - x ^ α * TauCeti.lowerIncompleteGamma (1 - α) x := by linarith
  rw [hdiff]
  constructor
  · have hmul_le := mul_le_mul_of_nonneg_left hlow_int.2 hxα_nn
    rw [hpow_mul] at hmul_le
    rw [neg_div]
    linarith
  · have hmul_nn := mul_nonneg hxα_nn hlow_int.1
    linarith

lemma condEdgeProb_le_mul_rpow {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    condEdgeProb α x ≤ (1 + Real.Gamma (1 - α)) * x ^ α := by
  have hb := (lemma_cond_edge_prob_bounds hα0 hα1 hx le_rfl).2
  rw [Real.one_rpow, mul_one] at hb
  have hΓ_nn : 0 ≤ Real.Gamma (1 - α) := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
  have hexp1 : Real.Gamma (1 - α) * Real.exp (-x * 1) ≤ Real.Gamma (1 - α) := by
    simpa only [mul_one] using mul_le_of_le_one_right hΓ_nn (Real.exp_le_one_iff.mpr (by linarith))
  calc condEdgeProb α x ≤ x ^ α * (1 + Real.Gamma (1 - α) * Real.exp (-x * 1)) := hb
    _ ≤ x ^ α * (1 + Real.Gamma (1 - α)) := by gcongr
    _ = (1 + Real.Gamma (1 - α)) * x ^ α := by ring

lemma integrable_exp_neg_alpha {α : ℝ} (hα0 : 0 < α) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun w : ℝ ↦ Real.exp (-c * w ^ α)) (paretoMeasure 1 α) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have hwα : 0 ≤ w ^ α := Real.rpow_nonneg (zero_le_one.trans hw) _
  nlinarith

lemma paretoMeasure_real_Iic_eq {α b : ℝ} (hα0 : 0 < α) (hb : 1 ≤ b) :
    (paretoMeasure 1 α).real (Iic b) = 1 - b ^ (-α) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  rw [← ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα0 b,
    ite_eq_right (not_lt.mpr hb)]
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  rw [one_div, Real.inv_rpow hb0.le, Real.rpow_neg hb0.le]

lemma isolated_expectation_eq {α : ℝ} (hα0 : 0 < α) {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    (∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α ε)) =
      (n : ℝ) * ∫ w : ℝ, (1 - condEdgeProb α (ε * w)) ^ (n - 1) ∂(paretoMeasure 1 α) := by
  rw [integral_inhomogeneousGraphMeasure_isolatedVertexCount hα0 hε]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw
  rw [condEdgeProb_eq_one_sub hα0 hε (zero_le_one.trans hw)]

lemma condEdgeProb_pow_aestronglyMeasurable {α : ℝ} (hα0 : 0 < α) {ε : ℝ}
    (hε : 0 ≤ ε) (m : ℕ) :
    AEStronglyMeasurable (fun w : ℝ ↦ (1 - condEdgeProb α (ε * w)) ^ m) (paretoMeasure 1 α) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-ε * p.1 * p.2)) := by fun_prop
  have hint_m : Measurable (fun w : ℝ ↦ ∫ u, Real.exp (-ε * w * u) ∂μ) :=
    hsm.integral_prod_right.measurable
  refine ((hint_m.pow_const m).aestronglyMeasurable).congr ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw
  rw [condEdgeProb_eq_one_sub hα0 hε (zero_le_one.trans hw)]

lemma integrable_condEdgeProb_pow {α : ℝ} (hα0 : 0 < α) {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    Integrable (fun w : ℝ ↦ (1 - condEdgeProb α (ε * w)) ^ m) (paretoMeasure 1 α) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  refine (integrable_const (1 : ℝ)).mono' (condEdgeProb_pow_aestronglyMeasurable hα0 hε m) ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw
  obtain ⟨h0, h1⟩ := condEdgeProb_mem_Icc hα0 (mul_nonneg hε (zero_le_one.trans hw))
  rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr h1) _)]
  exact pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self 1 h0)

private lemma one_add_mul_exp_neg_mul_le {t K : ℝ} (ht : 1 ≤ t) (hK : 0 < K) :
    (t + 1) * Real.exp (-(t * K)) ≤ (4 / K) * Real.exp (-(K / 2)) := by
  have ht1 : t + 1 ≤ 2 * t := by linarith
  have h1 : t * Real.exp (-(t * K / 2)) ≤ 2 / K := by
    have hadd : t * K / 2 + 1 ≤ Real.exp (t * K / 2) := Real.add_one_le_exp _
    have hmul_pos : 0 < t * K / 2 := by positivity
    rw [Real.exp_neg, ← div_eq_mul_inv]
    calc t / Real.exp (t * K / 2) ≤ t / (t * K / 2) :=
          div_le_div_of_nonneg_left (by linarith) hmul_pos (by linarith)
      _ = 2 / K := by field_simp [(by linarith : t ≠ 0), hK.ne']
  have h2 : Real.exp (-(t * K / 2)) ≤ Real.exp (-(K / 2)) := by
    rw [Real.exp_le_exp]; nlinarith
  have hexp_split : Real.exp (-(t * K)) = Real.exp (-(t * K / 2)) * Real.exp (-(t * K / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (t + 1) * Real.exp (-(t * K))
      ≤ (2 * t) * (Real.exp (-(t * K / 2)) * Real.exp (-(t * K / 2))) := by
        rw [← hexp_split]
        exact mul_le_mul_of_nonneg_right ht1 (Real.exp_pos _).le
    _ = 2 * (t * Real.exp (-(t * K / 2))) * Real.exp (-(t * K / 2)) := by ring
    _ ≤ 2 * (2 / K) * Real.exp (-(K / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h2 (Real.exp_pos _).le (by positivity)
    _ = (4 / K) * Real.exp (-(K / 2)) := by ring

private lemma pareto_exp_neg_rpow_lower {α lam : ℝ} (hα0 : 0 < α) (hlam : 0 < lam) :
    (lam ≤ 1 → (1 / 2 : ℝ) * Real.exp (-2) ≤
      ∫ w : ℝ, Real.exp (-lam * w ^ α) ∂(paretoMeasure 1 α)) ∧
    (1 < lam → (Real.exp (-1) / (lam + 1)) * Real.exp (-lam) ≤
      ∫ w : ℝ, Real.exp (-lam * w ^ α) ∂(paretoMeasure 1 α)) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hae1 : ∀ᵐ w ∂μ, 1 ≤ w := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
  have hG_int : Integrable (fun w : ℝ ↦ Real.exp (-lam * w ^ α)) μ :=
    integrable_exp_neg_alpha hα0 hlam.le
  constructor
  · intro hlam1
    have h2_ge : (1 : ℝ) ≤ 2 ^ (1 / α) := Real.one_le_rpow (by norm_num) (by positivity)
    have hμ_2 : μ.real (Iic (2 ^ (1 / α))) = 1 / 2 := by
      rw [paretoMeasure_real_Iic_eq hα0 h2_ge, ← Real.rpow_mul (by norm_num),
        mul_neg, one_div_mul_cancel hα0.ne', Real.rpow_neg_one]
      norm_num
    have hset : ∫ w in Iic ((2 : ℝ) ^ (1 / α)), Real.exp (-lam * w ^ α) ∂μ ≤
        ∫ w : ℝ, Real.exp (-lam * w ^ α) ∂μ :=
      setIntegral_le_integral hG_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hlow : ∫ _w in Iic ((2 : ℝ) ^ (1 / α)), Real.exp (-2) ∂μ ≤
        ∫ w in Iic ((2 : ℝ) ^ (1 / α)), Real.exp (-lam * w ^ α) ∂μ := by
      refine integral_mono_ae (integrableOn_const (hs := measure_ne_top μ _))
        hG_int.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hae1] with w hw2 hw1
      rw [Real.exp_le_exp]
      have hwα_le : w ^ α ≤ 2 := by
        have := Real.rpow_le_rpow (zero_le_one.trans hw1) (Set.mem_Iic.mp hw2) hα0.le
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα0.ne', Real.rpow_one] at this
      nlinarith [Real.rpow_nonneg (zero_le_one.trans hw1) α]
    rw [setIntegral_const, smul_eq_mul, hμ_2] at hlow
    exact hlow.trans hset
  · intro _
    let b : ℝ := (1 + 1 / lam) ^ (1 / α)
    have hb_gt : 1 < b := Real.one_lt_rpow (by linarith [one_div_pos.mpr hlam]) (by positivity)
    have hμ_b : μ.real (Iic b) = 1 / (lam + 1) := by
      rw [paretoMeasure_real_Iic_eq hα0 hb_gt.le]
      dsimp only [b]
      rw [← Real.rpow_mul (by positivity), mul_neg, one_div_mul_cancel hα0.ne', Real.rpow_neg_one]
      field_simp [hlam.ne']; ring
    have hset : ∫ w in Iic b, Real.exp (-lam * w ^ α) ∂μ ≤
        ∫ w : ℝ, Real.exp (-lam * w ^ α) ∂μ :=
      setIntegral_le_integral hG_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hlow : ∫ _w in Iic b, Real.exp (-1) * Real.exp (-lam) ∂μ ≤
        ∫ w in Iic b, Real.exp (-lam * w ^ α) ∂μ := by
      refine integral_mono_ae (integrableOn_const (hs := measure_ne_top μ _))
        hG_int.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hae1] with w hwb hw1
      rw [← Real.exp_add, Real.exp_le_exp]
      have hwα_le : w ^ α ≤ 1 + 1 / lam := by
        have := Real.rpow_le_rpow (zero_le_one.trans hw1) (Set.mem_Iic.mp hwb) hα0.le
        dsimp only [b] at this
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at this
      have hmul : lam * w ^ α ≤ lam * (1 + 1 / lam) := mul_le_mul_of_nonneg_left hwα_le hlam.le
      have h1lam : lam * (1 + 1 / lam) = lam + 1 := by field_simp [hlam.ne']
      linarith
    rw [setIntegral_const, smul_eq_mul, hμ_b] at hlow
    calc (Real.exp (-1) / (lam + 1)) * Real.exp (-lam)
        = (1 / (lam + 1)) * (Real.exp (-1) * Real.exp (-lam)) := by ring
      _ ≤ ∫ w : ℝ, Real.exp (-lam * w ^ α) ∂μ := hlow.trans hset

/-- Pareto tail ratio bound comparing the upper-tail integral of `H` against
`∫ w, exp (-lam * w ^ α) ∂(paretoMeasure 1 α)` in terms of `M ^ (-α)` and
`K = (1 / 2) * M ^ α - 1 ≥ 1`. -/
lemma tail_ratio_le_tailErr {α lam M K : ℝ} (hα0 : 0 < α) (hlam : 0 < lam)
    (hM_ge1 : 1 ≤ M) (hK_ge1 : 1 ≤ K) (hK_eq : K = (1 / 2) * M ^ α - 1)
    {H : ℝ → ℝ} (hH_int : Integrable H (paretoMeasure 1 α))
    (hH_le1 : ∀ᵐ w ∂(paretoMeasure 1 α), H w ≤ 1)
    (hH_tail_exp : 1 < lam → ∫ w in Ioi M, H w ∂(paretoMeasure 1 α) ≤
      Real.exp (-(1 / 2) * lam * M ^ α)) :
    (∫ w in Ioi M, H w ∂(paretoMeasure 1 α)) /
        (∫ w : ℝ, Real.exp (-lam * w ^ α) ∂(paretoMeasure 1 α)) ≤
      max (2 * Real.exp 2 * M ^ (-α)) ((4 * Real.exp 1 / K) * Real.exp (-(K / 2))) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  obtain ⟨hlow1, hlow2⟩ := pareto_exp_neg_rpow_lower hα0 hlam
  rcases le_or_gt lam 1 with hlam1 | hlam1
  · have htail_ub : ∫ w in Ioi M, H w ∂μ ≤ M ^ (-α) := by
      have hle1 : ∫ w in Ioi M, H w ∂μ ≤ ∫ _w in Ioi M, (1 : ℝ) ∂μ :=
        setIntegral_mono_ae hH_int.integrableOn (integrableOn_const (hs := measure_ne_top μ _))
          hH_le1
      have hμ_M : μ.real (Ioi M) = M ^ (-α) := by
        have hcompl : Ioi M = (Iic M)ᶜ := by ext w; simp
        rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ,
          paretoMeasure_real_Iic_eq hα0 hM_ge1]
        ring
      rw [setIntegral_const, smul_eq_mul, mul_one, hμ_M] at hle1
      exact hle1
    have hdiv_le :
        (∫ w in Ioi M, H w ∂μ) / (∫ w : ℝ, Real.exp (-lam * w ^ α) ∂μ) ≤
          2 * Real.exp 2 * M ^ (-α) := by
      calc (∫ w in Ioi M, H w ∂μ) / (∫ w : ℝ, Real.exp (-lam * w ^ α) ∂μ)
          ≤ M ^ (-α) / ((1 / 2 : ℝ) * Real.exp (-2)) :=
            div_le_div₀ (by positivity) htail_ub (by positivity) (hlow1 hlam1)
        _ = 2 * Real.exp 2 * M ^ (-α) := by
            rw [Real.exp_neg]; field_simp
    exact hdiv_le.trans (le_max_left _ _)
  · have hcomb := one_add_mul_exp_neg_mul_le hlam1.le (zero_lt_one.trans_le hK_ge1)
    have hdiv_le :
        (∫ w in Ioi M, H w ∂μ) / (∫ w : ℝ, Real.exp (-lam * w ^ α) ∂μ) ≤
          (4 * Real.exp 1 / K) * Real.exp (-(K / 2)) := by
      calc (∫ w in Ioi M, H w ∂μ) / (∫ w : ℝ, Real.exp (-lam * w ^ α) ∂μ)
          ≤ Real.exp (-(1 / 2) * lam * M ^ α) /
              ((Real.exp (-1) / (lam + 1)) * Real.exp (-lam)) :=
            div_le_div₀ (Real.exp_pos _).le (hH_tail_exp hlam1) (by positivity) (hlow2 hlam1)
        _ = Real.exp 1 * ((lam + 1) * (Real.exp (-(1 / 2) * lam * M ^ α) * Real.exp lam)) := by
            rw [div_mul_eq_div_div, div_div_eq_mul_div, Real.exp_neg, Real.exp_neg,
              div_inv_eq_mul, div_inv_eq_mul]
            ring
        _ = Real.exp 1 * ((lam + 1) * Real.exp (-(lam * K))) := by
            rw [← Real.exp_add]; congr 3; rw [hK_eq]; ring
        _ ≤ Real.exp 1 * ((4 / K) * Real.exp (-(K / 2))) :=
            mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
        _ = (4 * Real.exp 1 / K) * Real.exp (-(K / 2)) := by ring
    exact hdiv_le.trans (le_max_right _ _)

end Papers.arxiv_2212_08462

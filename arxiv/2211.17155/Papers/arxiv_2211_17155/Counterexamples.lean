module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.Defs
public import Papers.arxiv_2211_17155.EmpiricalChaining
public import Papers.arxiv_2211_17155.MetricEntropy
public import Papers.arxiv_2211_17155.GeometricMoM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.CATZero

import Papers.arxiv_2211_17155.Considerations
import Papers.arxiv_2211_17155.HilbertExamples
import Papers.arxiv_2211_17155.Breakdown
import Papers.arxiv_2211_17155.EmpiricalMeans
import Papers.arxiv_2211_17155.GeometricMoMInf
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Formal Refutations and Counterexamples for `arXiv:2211.17155`

Standard-Lean-axiom refutations and witnesses for `Med-Mean-arXiv.tex`: unrepairable power-MoM
corollaries and discrepancy witnesses
(`\label{prop_hilb_cover}`,
unbounded peeling supremum, unclipped `log n` at `n = 1` in `\label{thm_inf_conv}` /
`\label{thm_inf_mom}` / `\label{thm_inf_power_mom}`, omitted `Δ ≤ exp (-2 q^2)` in
`\label{thm_fin_mom}` / `\label{cor_fin_mom}`, ceiling slack `2 ε_q > R_q`, and the
`1 ≤ p < 2` population-$L^p$ envelope counterexample for `\label{Lemma1}`).
-/

public section

namespace Papers.arxiv_2211_17155

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

section SharedHelpers

private noncomputable def symThreePointMeasure (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac (-1) +
    ENNReal.ofReal b • Measure.dirac 1

private lemma symThreePoint_half_quarter_eq :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac (-1) +
      (1 / 4 : ℝ≥0∞) • Measure.dirac 1 : Measure ℝ) = symThreePointMeasure (1 / 2) (1 / 4) := by
  simp only [symThreePointMeasure, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat]

private lemma isProbabilityMeasure_symThreePointMeasure {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : a + 2 * b = 1) : IsProbabilityMeasure (symThreePointMeasure a b) := ⟨by
  simp only [symThreePointMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hb,
    show a + b + b = 1 by linarith, ENNReal.ofReal_one]⟩

private lemma integrable_symThreePointMeasure (a b : ℝ) (f : ℝ → ℝ) :
    Integrable f (symThreePointMeasure a b) :=
  (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_symThreePointMeasure {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : ℝ → ℝ) :
    ∫ y, f y ∂(symThreePointMeasure a b) = a * f 0 + b * f (-1) + b * f 1 := by
  have hi (c x : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [symThreePointMeasure, integral_add_measure ((hi a 0).add_measure (hi b (-1))) (hi b 1),
    integral_add_measure (hi a 0) (hi b (-1)), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul]

private lemma rpow_three_halves_add_ge_two (x : ℝ) :
    (2 : ℝ) ≤ |x - 1| ^ (3 / 2 : ℝ) + |x + 1| ^ (3 / 2 : ℝ) := by
  have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * |x - 1| + (1 / 2 : ℝ) * |x + 1| := by
    linarith [neg_le_abs (x - 1), le_abs_self (x + 1)]
  have hr := Real.rpow_le_rpow zero_le_one h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hj := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).2 (abs_nonneg (x - 1))
    (abs_nonneg (x + 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [Real.one_rpow] at hr; simp only [smul_eq_mul] at hj; linarith

private lemma exp_neg_eighth_props : let Δ := Real.exp (-(1 / 8 : ℝ))
    Δ ∈ Set.Ioo (0 : ℝ) 1 ∧ Δ ≤ Real.exp (-2 * (1 / 4) ^ 2) ∧ Δ ≤ 8 / 9 ∧
      (1 : ℕ) = ⌈(1 / (2 * (1 / 4 : ℝ) ^ 2)) * Real.log (1 / Δ)⌉₊ ∧
      (1 : ℝ) = (1 / (2 * (1 / 4 : ℝ) ^ 2)) * Real.log (1 / Δ) := by
  intro Δ; have hl : (1 / (2 * (1 / 4 : ℝ) ^ 2)) * Real.log (1 / Δ) = 1 := by
    rw [one_div (Real.exp _), Real.log_inv, Real.log_exp]; norm_num
  have h89 : Δ ≤ 8 / 9 := by
    rw [show Δ = (Real.exp (1 / 8 : ℝ))⁻¹ from Real.exp_neg _]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 8)
      (by linarith [Real.add_one_le_exp (1 / 8 : ℝ)])).trans_eq (by norm_num)
  exact ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩,
    Real.exp_le_exp.mpr (by norm_num), h89, by rw [hl]; norm_num, hl.symm⟩

private lemma hasMetricBallEntropy_real_zero : HasMetricBallEntropy (0 : ℝ) 4 1 := by
  rw [hasMetricBallEntropy_iff]; refine ⟨by norm_num, one_pos, fun r τ hτ hτr ↦ ?_⟩
  have hr0 : 0 ≤ r := hτ.le.trans hτr
  set N := Metric.coveringNumber (Real.toNNReal τ) (Metric.closedBall (0 : ℝ) r)
  have hfin : (N : ℝ≥0∞) ≤ 1 + 2 * r.toNNReal / τ.toNNReal := by
    have h := TauCeti.coveringNumber_le_of_subset_closedBall (E := ℝ)
      (A := Metric.closedBall (0 : ℝ) r) (x := 0) (r := Real.toNNReal r) (ε := Real.toNNReal τ)
      (Real.toNNReal_pos.mpr hτ).ne' (by simp [Real.coe_toNNReal r hr0])
    rwa [Module.finrank_self ℝ, pow_one] at h
  have hcov_lt : N ≠ ⊤ := fun ht ↦ by
    rw [ht] at hfin; exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.div_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
      (ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr hτ).ne')⟩ (top_le_iff.mp hfin)
  obtain ⟨hne, hnat⟩ := enat_ne_top_and_toNat_le_of_le
    (Metric.externalCoveringNumber_le_coveringNumber _ _) hcov_lt
  have hcoe : ENNReal.ofReal (N.toNat : ℝ) ≤ ENNReal.ofReal (1 + 2 * r / τ) := by
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_div_of_pos hτ, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat, ← Real.coe_toNNReal r hr0, ← Real.coe_toNNReal τ hτ.le,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    exact (calc ((N.toNat : ℕ∞) : ℝ≥0∞) = ↑N := by rw [ENat.natCast_toNat hcov_lt]
      _ ≤ _ := hfin)
  have h1r : 1 ≤ r / τ := (one_le_div hτ).mpr hτr
  exact ⟨hne, hnat.trans (((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcoe).trans (by
    rw [Real.rpow_one]; linarith [show 4 * r / τ = 4 * (r / τ) by ring,
      show 2 * r / τ = 2 * (r / τ) by ring]))⟩

private lemma symThreePoint_power_setup {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hsum : a + 2 * b = 1) :
    let P := symThreePointMeasure a b
    IsProbabilityMeasure P ∧ HasFiniteDistanceMoment 2 P ∧ frechetStdDev P 0 = √(2 * b) ∧
      (∀ x : ℝ, dist x 0 ^ (3 / 2 : ℝ) ≤
        a⁻¹ * ∫ y, (dist x y ^ (3 / 2 : ℝ) - dist 0 y ^ (3 / 2 : ℝ)) ∂P) ∧
      IsGeneralFrechetMean P (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) 0 ∧
      a ≤ powerGeodesicInfGap P (3 / 2) 0 ∧ HasWeakVCEntropy P (fun u v ↦ dist u v ^ (3 / 2 : ℝ))
        0 (powerVarConst (3 / 2) a) (2 - 2 / (3 / 2 : ℝ)) 2 2 := by
  intro P; have hprob := isProbabilityMeasure_symThreePointMeasure ha.le hb hsum
  have hP2 := hasFiniteDistanceMoment_two_iff.mpr ⟨0, integrable_symThreePointMeasure a b _⟩
  have hσ : frechetStdDev P 0 = √(2 * b) := by
    rw [frechetStdDev_def, frechetVariance_def, integral_symThreePointMeasure ha.le hb]
    simp [Real.dist_eq, ← two_mul]
  have hdiff (x : ℝ) : a * dist x 0 ^ (3 / 2 : ℝ) ≤
      ∫ y, (dist x y ^ (3 / 2 : ℝ) - dist 0 y ^ (3 / 2 : ℝ)) ∂P := by
    have hi := integrable_symThreePointMeasure a b
    rw [integral_sub (hi _) (hi _), integral_symThreePointMeasure ha.le hb,
      integral_symThreePointMeasure ha.le hb]
    simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg, abs_zero, abs_one, Real.one_rpow,
      Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, zero_add]
    rw [show x - (-1 : ℝ) = x + 1 by ring]; nlinarith [rpow_three_halves_add_ge_two x]
  have hB_ineq (x : ℝ) : dist x 0 ^ (3 / 2 : ℝ) ≤
      a⁻¹ * ∫ y, (dist x y ^ (3 / 2 : ℝ) - dist 0 y ^ (3 / 2 : ℝ)) ∂P :=
    (le_inv_mul_iff₀ ha).mpr (hdiff x)
  have hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) 0 :=
    isGeneralFrechetMean_iff.mpr ⟨fun _ ↦ integrable_symThreePointMeasure a b _, fun x ↦ by
      have h := hdiff x; rw [integral_sub (integrable_symThreePointMeasure a b _)
        (integrable_symThreePointMeasure a b _)] at h
      have := mul_nonneg ha.le (Real.rpow_nonneg (dist_nonneg (x := x) (y := 0)) (3 / 2))
      simp only [frechetObjective_apply]; linarith⟩
  have hgap : a ≤ powerGeodesicInfGap P (3 / 2) 0 := by
    rw [powerGeodesicInfGap_def]; refine le_csInf ⟨_, 1, one_ne_zero, rfl⟩ ?_; rintro _ ⟨x, hx, rfl⟩
    have hd_pos : 0 < dist x 0 ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hx) _
    let F := frechetObjective P (fun u y ↦ dist u y ^ (3 / 2 : ℝ))
    let ratio : ℝ → ℝ := fun t ↦ (F (TauCeti.catZeroGeodesic 0 x t) -
      (t ^ ((3 / 2 : ℝ) / 2) + (1 - t) ^ ((3 / 2 : ℝ) / 2)) * F 0) /
      (t ^ ((3 / 2 : ℝ) / 2) * dist x 0 ^ (3 / 2 : ℝ))
    have hbdd : BddAbove (ratio '' Set.Ioc 0 1) := by
      refine ⟨(F x - F 0) / dist x 0 ^ (3 / 2 : ℝ), ?_⟩; rintro _ ⟨t, ht, rfl⟩
      have hcn_pt (y : ℝ) : dist (TauCeti.catZeroGeodesic 0 x t) y ^ (3 / 2 : ℝ) ≤
          (1 - t) ^ ((3 / 2 : ℝ) / 2) * dist 0 y ^ (3 / 2 : ℝ) +
            t ^ ((3 / 2 : ℝ) / 2) * dist x y ^ (3 / 2 : ℝ) := by
        have h := thm_gen_CN_catZeroGeodesic (α := 3 / 2) (0 : ℝ) x ⟨by norm_num, by norm_num⟩
          le_rfl ⟨ht.1.le, ht.2⟩ y
        rw [add_zero, Real.one_rpow, one_mul] at h; have := ht.1.le; have := sub_nonneg.mpr ht.2
        have : 0 ≤ (0 : ℝ) ^ (1 - (3 / 2 : ℝ) / 2) *
          (t * (1 - t) * dist (0 : ℝ) x ^ 2) ^ ((3 / 2 : ℝ) / 2) := by positivity
        linarith
      have hi := integrable_symThreePointMeasure a b
      have hcn := integral_mono (hi _) (((hi _).const_mul _).add ((hi _).const_mul _)) hcn_pt
      simp only [Pi.add_apply] at hcn; rw [integral_add ((hi _).const_mul _) ((hi _).const_mul _),
        integral_const_mul, integral_const_mul] at hcn
      dsimp only [ratio, F]; rw [div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos ht.1 _) hd_pos)
        hd_pos]; simp only [frechetObjective_apply] at hcn ⊢; nlinarith [hd_pos]
    have h1_mem : (F x - F 0) / dist x 0 ^ (3 / 2 : ℝ) ∈ ratio '' Set.Ioc 0 1 := ⟨1,
      ⟨zero_lt_one, le_rfl⟩, by simp [ratio, F, TauCeti.catZeroGeodesic_one,
        Real.zero_rpow (by norm_num : (3 / 2 : ℝ) / 2 ≠ 0)]⟩
    have h1_ge : a ≤ (F x - F 0) / dist x 0 ^ (3 / 2 : ℝ) := by
      rw [le_div_iff₀ hd_pos]; dsimp only [F]; rw [frechetObjective_apply, frechetObjective_apply,
        ← integral_sub (integrable_symThreePointMeasure a b _)
          (integrable_symThreePointMeasure a b _)]
      exact hdiff x
    rw [powerGeodesicGap_def]; exact h1_ge.trans (le_csSup hbdd h1_mem)
  have hB1 := prop_npc_cover hP2 ⟨by norm_num, by norm_num⟩ hxStar
    (hasVarianceInequality_power ⟨by norm_num, by norm_num⟩ ha hB_ineq)
    hasMetricBallEntropy_real_zero
  rw [show (4 : ℝ) ^ ((3 / 2 : ℝ) - 1) = 2 by rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
    show (1 : ℝ) / ((3 / 2 : ℝ) - 1) = 2 by norm_num] at hB1
  exact ⟨hprob, hP2, hσ, hB_ineq, hxStar, hgap, hB1⟩

private lemma hasCurvatureEntropy_four_one_of_weakVC {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {P : Measure M} {η : M → M → ℝ} {xStar : M} {K β : ℝ}
    (hB1 : HasWeakVCEntropy P η xStar K β 2 2) : HasCurvatureEntropy P η xStar K β 4 1 := by
  obtain ⟨_, _, hcov⟩ := hasWeakVCEntropy_iff.mp hB1
  refine hasCurvatureEntropy_iff.mpr ⟨by norm_num, one_pos, fun δ hδ n _ X τ hτ hτ_le ↦ ?_⟩
  obtain ⟨hne, hle⟩ := hcov δ hδ n X τ hτ hτ_le
  set N := (Metric.externalCoveringNumber (Real.toNNReal (τ *
    ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
    (ProbabilityTheory.toEmpiricalL2 X '' frechetFunctionClass P η xStar δ)).toNat
  rw [show (2 / τ) ^ (2 : ℝ) = 4 / τ ^ (2 * (1 : ℝ)) by
    rw [mul_one, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, div_pow]; norm_num] at hle
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · exact ⟨hne, by rw [hN0, Nat.cast_zero, Real.log_zero]; positivity⟩
  · exact ⟨hne,
      ((Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hN_pos)).trans (by linarith)).trans hle⟩

private lemma powerMomFactor_three_halves_bounds :
    BddAbove (powerMomSet (3 / 2) (1 / 64)) ∧ 3 / 16 ≤ powerMomFactor (3 / 2) (1 / 64) := by
  have hbdd : BddAbove (powerMomSet (3 / 2) (1 / 64)) := ⟨1, fun v hv ↦ by
    rw [mem_powerMomSet] at hv; rcases hv with ⟨t, ht, δ, hδ, hineq, rfl⟩
    have hden : 0 < (1 + δ) ^ (1 - (3 / 2 : ℝ) / 2) * t ^ ((3 / 2 : ℝ) / 2) := by
      have := ht.1; positivity
    have hprod : (1 + δ) ^ (1 - (3 / 2 : ℝ) / 2) * (1 - t) ^ ((3 / 2 : ℝ) / 2) ≤ 1 := by
      linarith [(le_div_iff₀ hden).mp hineq, mul_pos (by norm_num : (0 : ℝ) < 1 / 64) hden]
    have hδ_le := Real.rpow_le_rpow hδ.le (by linarith : δ ≤ 1 + δ)
      (by norm_num : (0 : ℝ) ≤ 1 - 3 / 2 / 2)
    have ht_le := Real.rpow_le_one ht.1.le ht.2.le (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ) / 2)
    have h1mt : 0 ≤ (1 - t) ^ ((3 / 2 : ℝ) / 2) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
    have := ht.1; calc δ ^ (1 - (3 / 2 : ℝ) / 2) * t ^ ((3 / 2 : ℝ) / 2) *
        (1 - t) ^ ((3 / 2 : ℝ) / 2)
        ≤ (1 + δ) ^ (1 - (3 / 2 : ℝ) / 2) * 1 * (1 - t) ^ ((3 / 2 : ℝ) / 2) := by gcongr
      _ ≤ 1 := by rw [mul_one]; exact hprod⟩
  have h54 : (5 / 4 : ℝ) ^ (1 / 4 : ℝ) ≤ 5 / 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one _)
  have hden_le : (5 / 4 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ) ≤ 5 / 4 :=
    (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num))).trans h54
  have hineq : (1 / 64 : ℝ) ≤ (1 - (1 + (1 / 4 : ℝ)) ^ (1 - (3 / 2 : ℝ) / 2) *
      (1 - (3 / 4 : ℝ)) ^ ((3 / 2 : ℝ) / 2)) /
      ((1 + (1 / 4 : ℝ)) ^ (1 - (3 / 2 : ℝ) / 2) * (3 / 4 : ℝ) ^ ((3 / 2 : ℝ) / 2)) := by
    rw [show 1 + (1 / 4 : ℝ) = 5 / 4 by norm_num, show 1 - (3 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
      show 1 - (3 / 4 : ℝ) = 1 / 4 by norm_num, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num,
      le_div_iff₀ (by positivity)]
    have h14 : (1 / 4 : ℝ) ^ (3 / 4 : ℝ) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)).trans_eq
        (by rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)])
    have hnum_le : (5 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ) ≤ (5 / 4) * (1 / 2) :=
      mul_le_mul h54 h14 (by positivity) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hden_le (by norm_num : (0 : ℝ) ≤ 1 / 64)]
  have hval : (3 / 16 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 - (3 / 2 : ℝ) / 2) *
      (3 / 4 : ℝ) ^ ((3 / 2 : ℝ) / 2) * (1 - (3 / 4 : ℝ)) ^ ((3 / 2 : ℝ) / 2) := by
    rw [show 1 - (3 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show 1 - (3 / 4 : ℝ) = 1 / 4 by norm_num,
      show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num]
    have h14 : (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ) = 1 / 4 := by
      rw [← Real.rpow_add (by norm_num), show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
    have h34 : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ (3 / 4 : ℝ) := (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num))
    nlinarith [h14]
  rw [powerMomFactor_def]; exact ⟨hbdd, hval.trans (le_csSup hbdd (mem_powerMomSet.mpr ⟨3 / 4,
    ⟨by norm_num, by norm_num⟩, 1 / 4, by norm_num, hineq, rfl⟩))⟩

private lemma defeatingRadius_one_block_eq_zero {n : ℕ} (B : BlockPartition n 1) (X : Fin n → ℝ)
    {α : ℝ} (hα : 0 < α) {ρ z : ℝ} (hb : ∀ a : ℝ, blockObjective B X (fun u v ↦ dist u v ^ α) 0 a ≤
      ρ * blockObjective B X (fun u v ↦ dist u v ^ α) 0 z → a = z) :
    defeatingRadius B X (fun u v ↦ dist u v ^ α) ρ z = 0 := by
  refine le_antisymm ?_ (defeatingRadius_nonneg B X _ ρ z)
  refine (defeatingRadius_le_iff_of_isBounded B X _ ρ z
    (isBounded_defeatingRegion_dist_rpow B X hα one_pos ρ z) le_rfl).mpr fun a ha ↦ ?_
  rw [mem_defeatingRegion, defeatsByFraction_iff_nat] at ha
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j : Fin 1 ↦
    blockObjective B X (fun u v ↦ dist u v ^ α) j a ≤
      ρ * blockObjective B X (fun u v ↦ dist u v ^ α) j z).card)
  obtain rfl := Fin.eq_zero j; rw [hb a (Finset.mem_filter.mp hj).2, dist_self]

end SharedHelpers

section PowerMoMRefutations

/-- Every single-block partition `B : BlockPartition n 1` and sample `X : Fin n → ℝ` admits a
point `z₀ : ℝ` whose `(1 / 64)`-defeating radius for `η = d^(3/2)` equals `0`. -/
theorem exists_defeatingRadius_eq_zero_of_one_block {n : ℕ} (B : BlockPartition n 1)
    (X : Fin n → ℝ) :
    ∃ z₀ : ℝ, defeatingRadius B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) (1 / 64) z₀ = 0 := by
  let η : ℝ → ℝ → ℝ := fun u v ↦ dist u v ^ (3 / 2 : ℝ); let F := fun a ↦ blockObjective B X η 0 a
  have hF_cont : Continuous F := by
    simp only [F, blockObjective_def, η]; exact continuous_const.mul (continuous_finsetSum _
      fun i _ ↦ (continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num))
  obtain ⟨i₀, hi₀⟩ := B.nonempty 0
  have hcard_pos : (0 : ℝ) < (B.blocks 0).card := Nat.cast_pos.mpr (B.card_pos 0)
  have hF_nn (a : ℝ) : 0 ≤ F a := by
    dsimp only [F]; rw [blockObjective_apply]; exact mul_nonneg (inv_nonneg.mpr hcard_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
  let R₀ : ℝ := (F 0 * (B.blocks 0).card) ^ (2 / 3 : ℝ) + |X i₀| + 1
  have hR₀_nn : 0 ≤ R₀ := by have := hF_nn 0; positivity
  obtain ⟨z₀, _, hz₀_min⟩ := (isCompact_closedBall (0 : ℝ) R₀).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR₀_nn⟩ hF_cont.continuousOn
  have hz₀_all (a : ℝ) : F z₀ ≤ F a := by
    by_cases ha : a ∈ Metric.closedBall (0 : ℝ) R₀
    · exact hz₀_min ha
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ha
      have hdist : (F 0 * (B.blocks 0).card) ^ (2 / 3 : ℝ) < dist a (X i₀) := by
        rw [Real.dist_eq]; linarith [abs_sub_abs_le_abs_sub a (X i₀)]
      have hpow : F 0 * (B.blocks 0).card < dist a (X i₀) ^ (3 / 2 : ℝ) := by
        have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (mul_nonneg (hF_nn 0) hcard_pos.le) _)
          hdist (by norm_num : (0 : ℝ) < 3 / 2)
        rwa [← Real.rpow_mul (mul_nonneg (hF_nn 0) hcard_pos.le),
          show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
      have hFa : F 0 < F a := by
        have hF0 : F 0 = ((B.blocks 0).card : ℝ)⁻¹ * (F 0 * (B.blocks 0).card) := by
          field_simp [hcard_pos.ne']
        have hFa_eq : F a = ((B.blocks 0).card : ℝ)⁻¹ * ∑ i ∈ B.blocks 0,
            dist a (X i) ^ (3 / 2 : ℝ) := by dsimp only [F]; rw [blockObjective_apply]
        rw [hF0, hFa_eq]; exact mul_lt_mul_of_pos_left (hpow.trans_le (Finset.single_le_sum
          (fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) hi₀)) (inv_pos.mpr hcard_pos)
      exact (hz₀_min (Metric.mem_closedBall_self hR₀_nn)).trans hFa.le
  refine ⟨z₀, defeatingRadius_one_block_eq_zero B X (by norm_num) fun a hFa ↦ ?_⟩
  have hFz0 : F z₀ = 0 := by linarith [hF_nn z₀, hz₀_all a]
  have hFa0 : F a = 0 := by linarith [hF_nn a]
  have hterm0 (z : ℝ) (hz : F z = 0) : z = X i₀ := by
    have hle : ((B.blocks 0).card : ℝ)⁻¹ * dist z (X i₀) ^ (3 / 2 : ℝ) ≤ F z := by
      dsimp only [F]; rw [blockObjective_apply]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) hi₀)
        (inv_nonneg.mpr hcard_pos.le)
    have hpow0 : dist z (X i₀) ^ (3 / 2 : ℝ) = 0 :=
      le_antisymm (by nlinarith [inv_pos.mpr hcard_pos, hle, hz]) (Real.rpow_nonneg dist_nonneg _)
    exact dist_eq_zero.mp ((Real.rpow_eq_zero dist_nonneg (by norm_num)).mp hpow0)
  rw [hterm0 a hFa0, hterm0 z₀ hFz0]

/-- Counterexample `ρ`-geometric-median-of-means estimator for `k = 1`, `n = 1 * 2 ^ 60`. -/
noncomputable def powerCounterexampleMM (B : BlockPartition (1 * 2 ^ 60) 1)
    (X : Fin (1 * 2 ^ 60) → ℝ) : ℝ :=
  if defeatingRadius B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) (1 / 64) (1 / 4) = 0 then 1 / 4
  else Classical.choose (exists_defeatingRadius_eq_zero_of_one_block B X)

/-- Unapplied definitional expansion of `powerCounterexampleMM`. -/
theorem powerCounterexampleMM_def (B : BlockPartition (1 * 2 ^ 60) 1) :
    powerCounterexampleMM B = fun X ↦
      if defeatingRadius B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) (1 / 64) (1 / 4) = 0 then 1 / 4
      else Classical.choose (exists_defeatingRadius_eq_zero_of_one_block B X) := by rfl

/-- Pointwise evaluation of `powerCounterexampleMM`. -/
@[simp] theorem powerCounterexampleMM_apply (B : BlockPartition (1 * 2 ^ 60) 1)
    (X : Fin (1 * 2 ^ 60) → ℝ) : powerCounterexampleMM B X =
      if defeatingRadius B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) (1 / 64) (1 / 4) = 0 then 1 / 4
      else Classical.choose (exists_defeatingRadius_eq_zero_of_one_block B X) := by rfl

/-- `powerCounterexampleMM B X` is a valid `(1 / 64)`-geometric-median-of-means estimator. -/
theorem isRhoGeometricMoM_powerCounterexampleMM (B : BlockPartition (1 * 2 ^ 60) 1)
    (X : Fin (1 * 2 ^ 60) → ℝ) :
    IsRhoGeometricMoM B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) (1 / 64)
      (powerCounterexampleMM B X) := by
  let η : ℝ → ℝ → ℝ := fun u v ↦ dist u v ^ (3 / 2 : ℝ)
  refine (isRhoGeometricMoM_iff_forall_le_of_isBounded fun z ↦
    isBounded_defeatingRegion_dist_rpow B X (by norm_num) one_pos (1 / 64) z).mpr fun x ↦ ?_
  have hr0 : defeatingRadius B X η (1 / 64) (powerCounterexampleMM B X) = 0 := by
    rw [powerCounterexampleMM_apply]; split_ifs with h
    exacts [h, Classical.choose_spec (exists_defeatingRadius_eq_zero_of_one_block B X)]
  rw [hr0]; exact defeatingRadius_nonneg B X η (1 / 64) x

private lemma chebyshev_count_ge_div_eight {n : ℕ} [NeZero n] (c : ℝ) (hc : c = 1 ∨ c = -1) :
    let P := symThreePointMeasure (1 / 2) (1 / 4); let μ_n := Measure.pi fun _ : Fin n ↦ P
    μ_n.real {X : Fin n → ℝ | ((Finset.univ.filter fun i : Fin n ↦ X i = c).card : ℝ) <
      (n : ℝ) / 8} ≤ 12 / (n : ℝ) := by
  intro P μ_n; have := isProbabilityMeasure_symThreePointMeasure (a := 1 / 2) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  let f : ℝ → ℝ := fun y ↦ (if y = c then (1 : ℝ) else 0) - 1 / 4
  have hf_meas : Measurable f :=
    (Measurable.ite (measurableSet_singleton c) measurable_const measurable_const).sub_const _
  have hf_mean : ∫ y, f y ∂P = 0 := by
    rw [integral_symThreePointMeasure (by norm_num) (by norm_num)]
    rcases hc with rfl | rfl <;> simp [f] <;> norm_num
  have hf_sq : ∫ y, f y ^ 2 ∂P = 3 / 16 := by
    rw [integral_symThreePointMeasure (by norm_num) (by norm_num)]
    rcases hc with rfl | rfl <;> simp [f] <;> norm_num
  let S : (Fin n → ℝ) → ℝ := fun X ↦ ∑ i : Fin n, f (X i)
  have hterm_int (i j : Fin n) : Integrable (fun X : Fin n → ℝ ↦ f (X i) * f (X j)) μ_n :=
    (integrable_const (1 : ℝ)).mono' ((hf_meas.comp (measurable_pi_apply i)).mul
        (hf_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hbd (y : ℝ) : |f y| ≤ 1 := by dsimp only [f]; split_ifs <;> norm_num
        exact (mul_le_mul (hbd _) (hbd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hS_sq_eq (X : Fin n → ℝ) : S X ^ 2 = ∑ i : Fin n, ∑ j : Fin n, f (X i) * f (X j) := by
    dsimp only [S]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hind : iIndepFun (fun (i : Fin n) (X : Fin n → ℝ) ↦ f (X i)) μ_n :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hterm_eval (i j : Fin n) :
      ∫ X : Fin n → ℝ, f (X i) * f (X j) ∂μ_n = if i = j then 3 / 16 else 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i; by_cases hij : i = j
    · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have heq := (integral_map (μ := μ_n) hmp.measurable.aemeasurable
        (hf_meas.pow_const 2).aestronglyMeasurable).symm
      rw [hmp.map_eq] at heq; simpa only [Function.comp_def, sq] using heq.trans hf_sq
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have hi0 : ∫ X : Fin n → ℝ, f (X i) ∂μ_n = 0 := by
        have heq := (integral_map (μ := μ_n) hmp.measurable.aemeasurable
          hf_meas.aestronglyMeasurable).symm
        rw [hmp.map_eq] at heq; exact heq.trans hf_mean
      rw [(hind.indepFun hij).integral_fun_mul_eq_mul_integral
        (hf_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hf_meas.comp (measurable_pi_apply j)).aestronglyMeasurable, hi0, zero_mul]
  have hS_sq_int : Integrable (fun X ↦ S X ^ 2) μ_n := by
    simp_rw [hS_sq_eq]; exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
  have hS_sq_eval : ∫ X : Fin n → ℝ, S X ^ 2 ∂μ_n = (n : ℝ) * (3 / 16) := by
    simp_rw [hS_sq_eq]; rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
    have hrow (i : Fin n) : ∫ X : Fin n → ℝ, ∑ j : Fin n, f (X i) * f (X j) ∂μ_n = 3 / 16 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]; simp_rw [hterm_eval]; simp
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let t : ℝ := ((n : ℝ) / 8) ^ 2; have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ_n)
    (Filter.Eventually.of_forall fun X ↦ sq_nonneg (S X)) hS_sq_int t
  have hsub : {X : Fin n → ℝ | ((Finset.univ.filter fun i : Fin n ↦ X i = c).card : ℝ) <
      (n : ℝ) / 8} ⊆ {X : Fin n → ℝ | t ≤ S X ^ 2} := fun X hX ↦ by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    have hS_eq : S X = ((Finset.univ.filter fun i : Fin n ↦ X i = c).card : ℝ) - (n : ℝ) / 4 := by
      simp [S, f, Finset.sum_sub_distrib, div_eq_mul_inv]
    dsimp only [t]; nlinarith [neg_nonpos.mpr (div_nonneg hn_pos.le (by norm_num : (0 : ℝ) ≤ 8))]
  have hmeas_le : t * μ_n.real {X : Fin n → ℝ | ((Finset.univ.filter fun i : Fin n ↦
      X i = c).card : ℝ) < (n : ℝ) / 8} ≤ (n : ℝ) * (3 / 16) := (mul_le_mul_of_nonneg_left
    (measureReal_mono hsub) ht_pos.le).trans
    ((by simpa only [measureReal_def] using hmarkov : _ ≤ ∫ X, S X ^ 2 ∂μ_n).trans_eq hS_sq_eval)
  calc μ_n.real _ ≤ ((n : ℝ) * (3 / 16)) / t := (le_div_iff₀' ht_pos).mpr hmeas_le
    _ = 12 / (n : ℝ) := by dsimp only [t]; field_simp [hn_pos.ne']; ring

private lemma good_event_power_counterexample {n : ℕ} [NeZero n] (hn : 12800 ≤ n)
    (B : BlockPartition n 1) (hcard : (B.blocks 0).card = n) :
    let P := symThreePointMeasure (1 / 2) (1 / 4); let μ_n := Measure.pi fun _ : Fin n ↦ P
    ∃ G : Set (Fin n → ℝ), μ_n.real Gᶜ ≤ 1 / 100 ∧
      ∀ X ∈ G, defeatingRadius B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) (1 / 64) (1 / 4) = 0 := by
  intro P μ_n; have := isProbabilityMeasure_symThreePointMeasure (a := 1 / 2) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  let G : Set (Fin n → ℝ) := {X | (∀ i : Fin n, X i = 0 ∨ X i = -1 ∨ X i = 1) ∧
    (n : ℝ) / 8 ≤ ((Finset.univ.filter fun i : Fin n ↦ X i = 1).card : ℝ) ∧
    (n : ℝ) / 8 ≤ ((Finset.univ.filter fun i : Fin n ↦ X i = -1).card : ℝ)}
  refine ⟨G, ?_, fun X hX ↦ ?_⟩
  · let B0 : Set (Fin n → ℝ) := ⋃ i : Fin n, Function.eval i ⁻¹' ({(0 : ℝ), -1, 1} : Set ℝ)ᶜ
    let B1 : Set (Fin n → ℝ) :=
      {X : Fin n → ℝ | ((Finset.univ.filter fun i : Fin n ↦ X i = 1).card : ℝ) < (n : ℝ) / 8}
    let Bm1 : Set (Fin n → ℝ) :=
      {X : Fin n → ℝ | ((Finset.univ.filter fun i : Fin n ↦ X i = -1).card : ℝ) < (n : ℝ) / 8}
    have hsub : Gᶜ ⊆ B0 ∪ (B1 ∪ Bm1) := fun X hX ↦ by
      simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_and_or, not_le] at hX
      rcases hX with hsupp | h1 | hm1
      · push Not at hsupp; obtain ⟨i, hi1, hi2, hi3⟩ := hsupp
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, by simp [hi1, hi2, hi3]⟩)
      exacts [Or.inr (Or.inl h1), Or.inr (Or.inr hm1)]
    have hB0_null : μ_n B0 = 0 := measure_iUnion_null fun i ↦ by
      have hm := (Set.toFinite ({(0 : ℝ), -1, 1} : Set ℝ)).measurableSet.compl
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P) i).measure_preimage hm.nullMeasurableSet]
      dsimp only [P]; rw [symThreePointMeasure, add_apply, add_apply, smul_apply, smul_apply,
        smul_apply, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
      simp
    have h1 := chebyshev_count_ge_div_eight (n := n) 1 (Or.inl rfl)
    have hm1 := chebyshev_count_ge_div_eight (n := n) (-1) (Or.inr rfl)
    change μ_n.real B1 ≤ 12 / (n : ℝ) at h1; change μ_n.real Bm1 ≤ 12 / (n : ℝ) at hm1
    have hn_real : (12800 : ℝ) ≤ n := by exact_mod_cast hn
    have h24 : 24 / (n : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hB0_real : μ_n.real B0 = 0 := by simp [measureReal_def, hB0_null]
    have hsum_le : μ_n.real B0 + (μ_n.real B1 + μ_n.real Bm1) ≤ 24 / (n : ℝ) := by
      rw [hB0_real, zero_add]; exact (add_le_add h1 hm1).trans_eq (by ring)
    exact ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))).trans (hsum_le.trans h24)
  · have hBuniv : B.blocks 0 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hBobj (z : ℝ) : blockObjective B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) 0 z =
        (n : ℝ)⁻¹ * ∑ i : Fin n, dist z (X i) ^ (3 / 2 : ℝ) := by
      rw [blockObjective_apply, hcard]; simp_rw [hBuniv]
    have hobj_lb (a : ℝ) : 1 / 4 ≤ blockObjective B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) 0 a := by
      rw [hBobj]; let Sp := Finset.univ.filter fun i : Fin n ↦ X i = 1
      let Sm := Finset.univ.filter fun i : Fin n ↦ X i = -1
      have hdisj : Disjoint Sp Sm := Finset.disjoint_filter.mpr fun i _ h1 hm1 ↦ by linarith
      have hSp : ∑ i ∈ Sp, dist a (X i) ^ (3 / 2 : ℝ) = (Sp.card : ℝ) * |a - 1| ^ (3 / 2 : ℝ) :=
        (Finset.sum_congr rfl fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2, Real.dist_eq]).trans (by simp)
      have hSm : ∑ i ∈ Sm, dist a (X i) ^ (3 / 2 : ℝ) = (Sm.card : ℝ) * |a + 1| ^ (3 / 2 : ℝ) :=
        (Finset.sum_congr rfl fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2, Real.dist_eq, sub_neg_eq_add]).trans (by simp)
      have htot : (n : ℝ) / 4 ≤ ∑ i : Fin n, dist a (X i) ^ (3 / 2 : ℝ) := calc
        (n : ℝ) / 4 = ((n : ℝ) / 8) * 2 := by ring
        _ ≤ ((n : ℝ) / 8) * (|a - 1| ^ (3 / 2 : ℝ) + |a + 1| ^ (3 / 2 : ℝ)) := by
            gcongr; exact rpow_three_halves_add_ge_two a
        _ = ((n : ℝ) / 8) * |a - 1| ^ (3 / 2 : ℝ) + ((n : ℝ) / 8) * |a + 1| ^ (3 / 2 : ℝ) := by ring
        _ ≤ (Sp.card : ℝ) * |a - 1| ^ (3 / 2 : ℝ) + (Sm.card : ℝ) * |a + 1| ^ (3 / 2 : ℝ) := by
            have := hX.2.1; have := hX.2.2; gcongr
        _ = ∑ i ∈ Sp ∪ Sm, dist a (X i) ^ (3 / 2 : ℝ) := by rw [Finset.sum_union hdisj, hSp, hSm]
        _ ≤ ∑ i : Fin n, dist a (X i) ^ (3 / 2 : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _
      exact (by field_simp [hn_pos.ne'] : (1 / 4 : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) / 4)).trans_le
        (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le))
    have hobj_ub : blockObjective B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) 0 (1 / 4) < 4 := by
      rw [hBobj]
      have hpt (i : Fin n) : dist (1 / 4 : ℝ) (X i) ^ (3 / 2 : ℝ) ≤ (5 / 4 : ℝ) ^ 2 := by
        have habs : dist (1 / 4 : ℝ) (X i) ≤ 5 / 4 := by
          rw [Real.dist_eq]; rcases hX.1 i with hi | hi | hi <;> rw [hi] <;> norm_num
        simpa only [Real.rpow_two] using (Real.rpow_le_rpow dist_nonneg habs
          (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans (Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 5 / 4) (by norm_num : (3 / 2 : ℝ) ≤ 2))
      have hsum_le : ∑ i : Fin n, dist (1 / 4 : ℝ) (X i) ^ (3 / 2 : ℝ) ≤
          (n : ℝ) * (5 / 4 : ℝ) ^ 2 := (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by simp)
      exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)).trans_lt
        (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]; norm_num)
    exact defeatingRadius_one_block_eq_zero B X (by norm_num) fun a ha ↦
      absurd (by linarith [hobj_lb a] : False) id

/-- Joint non-vacuity witness for `\label{cor_fin_power_mom}` and `\label{cor_inf_power_mom}`. -/
theorem powerCounterexample_standing_witness :
    let n : ℕ := 1 * 2 ^ 60
    let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 4 : ℝ≥0∞) • Measure.dirac 1
    let B : BlockPartition n 1 := canonicalBlockPartition 1 (2 ^ 60)
    let α : ℝ := 3 / 2; let ρ : ℝ := 1 / 64; let B_α : ℝ := 1 / 2
    let q : ℝ := 1 / 4; let Δ : ℝ := Real.exp (-(1 / 8 : ℝ)); let xStar : ℝ := 0
    IsProbabilityMeasure P ∧ HasFiniteDistanceMoment 2 P ∧
      IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar ∧ 0 < B_α ∧
      (∀ x : ℝ, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P) ∧
      1 / 2 ≤ powerGeodesicInfGap P α xStar ∧ HasMetricBallEntropy xStar 4 1 ∧
      HasWeakVCEntropy P (fun u v ↦ dist u v ^ α) xStar (powerVarConst α B_α) (2 - 2 / α) 2 2 ∧
      HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
        (powerVarConst α B_α) (2 - 2 / α) 4 1 ∧
      1 = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ∧
      (1 : ℝ) = (1 / (2 * q ^ 2)) * Real.log (1 / Δ) ∧
      Δ ∈ Set.Ioo (0 : ℝ) 1 ∧ Δ ≤ Real.exp (-2 * q ^ 2) ∧ q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      1 ≤ n ∧ IsUniformBlockPartition B (2 ^ 60) ∧
      (∀ j : Fin 1, (n : ℝ) / 1 ≤ ((B.blocks j).card : ℝ)) ∧ 1 / 32 ≤ powerMomFactor α ρ := by
  dsimp only; rw [symThreePoint_half_quarter_eq]
  obtain ⟨hprob, hP2, _, hB_ineq, hxStar, hgap, hB1⟩ :=
    symThreePoint_power_setup (a := 1 / 2) (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hΔ, hΔle, _, hk, hkR⟩ := exp_neg_eighth_props
  have hunif := isUniformBlockPartition_canonicalBlockPartition 1 (2 ^ 60)
  have hcard : ∀ j : Fin 1, ((1 * 2 ^ 60 : ℕ) : ℝ) / 1 ≤
      (((canonicalBlockPartition 1 (2 ^ 60)).blocks j).card : ℝ) := fun j ↦ by
    rw [(isUniformBlockPartition_iff.mp hunif).1 j, div_one, one_mul]
  exact ⟨hprob, hP2, hxStar, by norm_num, hB_ineq, hgap, hasMetricBallEntropy_real_zero,
    hB1, hasCurvatureEntropy_four_one_of_weakVC hB1, hk, hkR, hΔ, hΔle, ⟨by norm_num, by norm_num⟩,
    by rw [one_mul]; exact Nat.one_le_pow _ _ zero_lt_two, hunif, hcard,
    le_trans (by norm_num) powerMomFactor_three_halves_bounds.2⟩

private lemma powerCounterexample_radii_lt_quarter :
    let P := symThreePointMeasure (1 / 2) (1 / 4)
    let n : ℕ := 1 * 2 ^ 60; let α : ℝ := 3 / 2; let ρ : ℝ := 1 / 64
    let B_α : ℝ := 1 / 2; let q : ℝ := 1 / 4; let Δ : ℝ := Real.exp (-(1 / 8 : ℝ))
    let C_fin := powerMomFactor α ρ ^ (-1 / α) *
      (16 * √(2 * powerVarConst α B_α) / q * (24 * √(2 * 2) + 2 / √(1 - 2 * q)))
    let C_inf := √(powerVarConst α B_α) * powerMomFactor α ρ ^ (-1 / α) *
      (infConvConst 4 1 / (q * √(1 - 2 * q)))
    √2 * C_fin * frechetStdDev P 0 * √(Real.log (1 / Δ) / n) < 1 / 4 ∧
      √2 * C_inf * frechetStdDev P 0 * (max 1 (Real.log n) * √(Real.log (1 / Δ) / n)) < 1 / 4 ∧
      1 / 100 < 1 - Δ := by
  dsimp only
  obtain ⟨_, _, hσ, _, _, _, _⟩ :=
    symThreePoint_power_setup (a := 1 / 2) (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hMp := powerMomFactor_three_halves_bounds.2
  have hM_rpow : powerMomFactor (3 / 2) (1 / 64) ^ (-1 / (3 / 2 : ℝ)) ≤ 4 := by
    have h4 : (1 / 8 : ℝ) ^ (-1 / (3 / 2 : ℝ)) = 4 := by
      rw [show (-1 / (3 / 2 : ℝ) : ℝ) = -(2 / 3) by norm_num, Real.rpow_neg (by norm_num),
        one_div, Real.inv_rpow (by norm_num), inv_inv, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = 2 by norm_num, Real.rpow_two]; norm_num
    rw [← h4, show (-1 / (3 / 2 : ℝ) : ℝ) = -(2 / 3) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) (le_trans (by norm_num) hMp) (by norm_num))
  have hK_le : powerVarConst (3 / 2) (1 / 2) ≤ 9 / 4 := by
    rw [powerVarConst_def, show -2 * (3 / 2 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one, one_div]
    have h2 : (1 / 2 : ℝ) ^ (-2 + 2 / (3 / 2 : ℝ)) ≤ 2 := by
      rw [show (-2 + 2 / (3 / 2 : ℝ) : ℝ) = -(2 / 3) by norm_num, Real.rpow_neg (by norm_num),
        one_div, Real.inv_rpow (by norm_num), inv_inv]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one _)
    nlinarith
  have hsqrtK : √(powerVarConst (3 / 2) (1 / 2)) ≤ 3 / 2 := (Real.sqrt_le_sqrt hK_le).trans_eq
    (by rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hsqrt2_le : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqrt2K : √(2 * powerVarConst (3 / 2) (1 / 2)) ≤ 3 := by
    rw [Real.sqrt_mul zero_le_two]
    exact (mul_le_mul hsqrt2_le hsqrtK (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hσ_le : frechetStdDev (symThreePointMeasure (1 / 2) (1 / 4)) 0 ≤ 1 := by
    rw [hσ, Real.sqrt_le_one]; norm_num
  have h12q : √(1 - 2 * (1 / 4 : ℝ)) = 1 / √2 := by
    rw [show 1 - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hq_den : 1 / 8 ≤ (1 / 4 : ℝ) * √(1 - 2 * (1 / 4 : ℝ)) := by
    rw [h12q]; linarith [(one_div_le_one_div zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)).mpr
      hsqrt2_le]
  have hlogΔ : Real.log (1 / Real.exp (-(1 / 8 : ℝ))) = 1 / 8 := by
    rw [one_div (Real.exp _), Real.log_inv, Real.log_exp]; ring
  have hsqrt_n : √(Real.log (1 / Real.exp (-(1 / 8 : ℝ))) / ((1 * 2 ^ 60 : ℕ) : ℝ)) ≤
      1 / (2 : ℝ) ^ 30 := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    rw [hlogΔ, div_pow, one_pow, show ((1 * 2 ^ 60 : ℕ) : ℝ) = ((2 : ℝ) ^ 30) ^ 2 by
      rw [one_mul]; push_cast; ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hfin_lt : √2 * (powerMomFactor (3 / 2) (1 / 64) ^ (-1 / (3 / 2 : ℝ)) *
        (16 * √(2 * powerVarConst (3 / 2) (1 / 2)) / (1 / 4) *
          (24 * √(2 * 2) + 2 / √(1 - 2 * (1 / 4))))) *
      frechetStdDev (symThreePointMeasure (1 / 2) (1 / 4)) 0 *
      √(Real.log (1 / Real.exp (-(1 / 8 : ℝ))) / ((1 * 2 ^ 60 : ℕ) : ℝ)) < 1 / 4 := by
    have hinner : 24 * √(2 * 2) + 2 / √(1 - 2 * (1 / 4 : ℝ)) ≤ 52 := by
      rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, h12q,
        div_div_eq_mul_div, div_one]; linarith
    have hsub : 16 * √(2 * powerVarConst (3 / 2) (1 / 2)) / (1 / 4) *
        (24 * √(2 * 2) + 2 / √(1 - 2 * (1 / 4))) ≤ 16 * 3 / (1 / 4) * 52 := by gcongr
    have hCfin : powerMomFactor (3 / 2) (1 / 64) ^ (-1 / (3 / 2 : ℝ)) *
        (16 * √(2 * powerVarConst (3 / 2) (1 / 2)) / (1 / 4) *
          (24 * √(2 * 2) + 2 / √(1 - 2 * (1 / 4)))) ≤ 4 * (16 * 3 / (1 / 4) * 52) :=
      mul_le_mul hM_rpow hsub (by positivity) (by norm_num)
    exact (mul_le_mul (mul_le_mul (mul_le_mul hsqrt2_le hCfin (by positivity) (by positivity))
      hσ_le (frechetStdDev_nonneg _ _) (by positivity)) hsqrt_n (by positivity)
      (by positivity)).trans_lt (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
  have hinfC_pos := (infConvConst_pos (by norm_num : (0 : ℝ) < 4) one_pos).le
  have hinfC_le : infConvConst 4 1 ≤ 3200 := by
    rw [infConvConst_def, rademacherConstInf_one, show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    have hsq3 : √(4 + Real.log 2) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith
  have hinf_lt : √2 * (√(powerVarConst (3 / 2) (1 / 2)) *
        powerMomFactor (3 / 2) (1 / 64) ^ (-1 / (3 / 2 : ℝ)) *
        (infConvConst 4 1 / ((1 / 4) * √(1 - 2 * (1 / 4))))) *
      frechetStdDev (symThreePointMeasure (1 / 2) (1 / 4)) 0 *
      (max 1 (Real.log ((1 * 2 ^ 60 : ℕ) : ℝ)) *
        √(Real.log (1 / Real.exp (-(1 / 8 : ℝ))) / ((1 * 2 ^ 60 : ℕ) : ℝ))) < 1 / 4 := by
    have hdiv_le : infConvConst 4 1 / ((1 / 4 : ℝ) * √(1 - 2 * (1 / 4 : ℝ))) ≤ 3200 * 8 :=
      (div_le_div₀ (by norm_num) hinfC_le (by norm_num) hq_den).trans_eq (by norm_num)
    have hCinf : √(powerVarConst (3 / 2) (1 / 2)) *
        powerMomFactor (3 / 2) (1 / 64) ^ (-1 / (3 / 2 : ℝ)) *
        (infConvConst 4 1 / (1 / 4 * √(1 - 2 * (1 / 4)))) ≤ (3 / 2) * 4 * (3200 * 8) := by gcongr
    have hlogn_le : max 1 (Real.log ((1 * 2 ^ 60 : ℕ) : ℝ)) ≤ 60 := by
      rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast; exact max_le (by norm_num) (by linarith)
    exact (mul_le_mul (mul_le_mul (mul_le_mul hsqrt2_le hCinf (by positivity) (by positivity))
      hσ_le (frechetStdDev_nonneg _ _) (by positivity)) (mul_le_mul hlogn_le hsqrt_n (by positivity)
      (by positivity)) (by positivity) (by positivity)).trans_lt (by norm_num)
  exact ⟨hfin_lt, hinf_lt, by linarith [exp_neg_eighth_props.2.2.1]⟩

private lemma powerCounterexample_prob_fail {R : ℝ} (hR : R < 1 / 4) :
    let n : ℕ := 1 * 2 ^ 60; let B : BlockPartition n 1 := canonicalBlockPartition 1 (2 ^ 60)
    let P : Measure ℝ := symThreePointMeasure (1 / 2) (1 / 4)
    ¬ (1 - Real.exp (-(1 / 8 : ℝ)) ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → ℝ | dist (powerCounterexampleMM B X) 0 ≤ R}) := by
  dsimp only; intro hle; have := isProbabilityMeasure_symThreePointMeasure (a := 1 / 2)
    (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have h14 : 12800 ≤ 1 * 2 ^ 60 := by
    rw [one_mul]; exact (by norm_num : 12800 ≤ 2 ^ 14).trans (Nat.pow_le_pow_right (by norm_num)
      (by norm_num))
  have hcard : ((canonicalBlockPartition 1 (2 ^ 60)).blocks 0).card = 1 * 2 ^ 60 := by
    rw [(isUniformBlockPartition_iff.mp (isUniformBlockPartition_canonicalBlockPartition 1 _)).1 0,
      one_mul]
  obtain ⟨G, hG_compl, hG_rad⟩ := good_event_power_counterexample h14 _ hcard
  have hsub : {X : Fin (1 * 2 ^ 60) → ℝ |
      dist (powerCounterexampleMM (canonicalBlockPartition 1 (2 ^ 60)) X) 0 ≤ R} ⊆ Gᶜ := by
    intro X hX hXG
    have hMM : powerCounterexampleMM (canonicalBlockPartition 1 (2 ^ 60)) X = 1 / 4 := by
      rw [powerCounterexampleMM_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hG_rad X hXG) h]
    rw [Set.mem_ofPred_eq, hMM, Real.dist_eq, sub_zero, abs_of_nonneg (by norm_num)] at hX
    linarith
  have hmeas_le := (measureReal_mono (μ := Measure.pi fun _ : Fin (1 * 2 ^ 60) ↦
    symThreePointMeasure (1 / 2) (1 / 4)) hsub).trans hG_compl
  linarith [powerCounterexample_radii_lt_quarter.2.2]

/-- Existential counterexample witness refuting `\label{cor_fin_power_mom}`. -/
theorem cor_fin_power_mom_counterexample :
    ∃ (n k : ℕ) (B : BlockPartition n k) (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (α ρ A D B_α Δ q : ℝ) (xStar : ℝ) (xMM : (Fin n → ℝ) → ℝ),
      α ∈ Set.Ioo (1 : ℝ) 2 ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < B_α ∧
        HasFiniteDistanceMoment 2 P ∧ IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar ∧
        (∀ x : ℝ, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P) ∧
        1 / 2 ≤ powerGeodesicInfGap P α xStar ∧ HasMetricBallEntropy xStar 4 1 ∧
        HasWeakVCEntropy P (fun u v ↦ dist u v ^ α) xStar
          (powerVarConst α B_α) (2 - 2 / α) A D ∧
        Δ ∈ Set.Ioo (0 : ℝ) 1 ∧ Δ ≤ Real.exp (-2 * q ^ 2) ∧ q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ∧
        (k : ℝ) = (1 / (2 * q ^ 2)) * Real.log (1 / Δ) ∧ IsUniformBlockPartition B (2 ^ 60) ∧
        (∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ)) ∧
        (∀ X : Fin n → ℝ, IsRhoGeometricMoM B X (fun u v ↦ dist u v ^ α) ρ (xMM X)) ∧
        ¬ (1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → ℝ | dist (xMM X) xStar ≤
          powerMomFactor α ρ ^ (-1 / α) *
            (16 * √(2 * powerVarConst α B_α) / q * (24 * √(A * D) + 2 / √(1 - 2 * q))) *
            frechetStdDev P xStar * √(Real.log (1 / Δ) / n)}) ∧
        ¬ (1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → ℝ | dist (xMM X) xStar ≤
          √2 * (powerMomFactor α ρ ^ (-1 / α) *
            (16 * √(2 * powerVarConst α B_α) / q * (24 * √(A * D) + 2 / √(1 - 2 * q)))) *
            frechetStdDev P xStar * √(Real.log (1 / Δ) / n)}) := by
  let n : ℕ := 1 * 2 ^ 60; let B := canonicalBlockPartition 1 (2 ^ 60)
  let P : Measure ℝ := symThreePointMeasure (1 / 2) (1 / 4); let Δ : ℝ := Real.exp (-(1 / 8 : ℝ))
  let C_fin := powerMomFactor (3 / 2) (1 / 64) ^ (-1 / (3 / 2 : ℝ)) *
    (16 * √(2 * powerVarConst (3 / 2) (1 / 2)) / (1 / 4) * (24 * √(2 * 2) + 2 / √(1 - 2 * (1 / 4))))
  have hP_eq := symThreePoint_half_quarter_eq
  obtain ⟨hprob, hP2, hxStar, _, hB_ineq, hgap, hB1', hB1, _, hk_eq, hk_real, hΔ, hΔ_le, hq, _,
    hunif, hcard, _⟩ := powerCounterexample_standing_witness
  rw [hP_eq] at hprob hP2 hxStar hB_ineq hgap hB1
  obtain ⟨hR_lt, _, _⟩ := powerCounterexample_radii_lt_quarter
  have h12 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hMp := powerMomFactor_three_halves_bounds.2
  have hK_nn : 0 ≤ powerVarConst (3 / 2) (1 / 2) := by rw [powerVarConst_def]; positivity
  have hrest : 0 ≤ C_fin * frechetStdDev P 0 * √(Real.log (1 / Δ) / n) := by
    dsimp only [C_fin]; have := frechetStdDev_nonneg P 0; positivity
  have hR_lit_lt : C_fin * frechetStdDev P 0 * √(Real.log (1 / Δ) / n) < 1 / 4 :=
    (le_trans (one_mul _).symm.le (mul_le_mul_of_nonneg_right h12 hrest)).trans_lt
      (by convert hR_lt using 1; ring)
  exact ⟨n, 1, B, P, hprob, 3 / 2, 1 / 64, 2, 2, 1 / 2, Δ, 1 / 4, 0, powerCounterexampleMM B,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, hP2, hxStar, hB_ineq,
    hgap, hB1', hB1, hΔ, hΔ_le, hq, hk_eq, by simpa only [Nat.cast_one] using hk_real, hunif,
    by simpa only [Nat.cast_one] using hcard, isRhoGeometricMoM_powerCounterexampleMM B,
    powerCounterexample_prob_fail hR_lit_lt, powerCounterexample_prob_fail hR_lt⟩

/-- Formal refutation of `\label{cor_fin_power_mom}`. -/
theorem not_cor_fin_power_mom :
    ¬ (∀ {M : Type} [MetricSpace M] [TopologicalSpace.SeparableSpace M] [TauCeti.IsCATZeroSpace M]
        [MeasurableSpace M] [OpensMeasurableSpace M] (P : Measure M) [IsProbabilityMeasure P]
        {n k : ℕ} (B : BlockPartition n k)
        (_ : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
        {α ρ A D B_α Δ q : ℝ} (_ : α ∈ Set.Ioo (1 : ℝ) 2) (_ : ρ ∈ Set.Ioo (0 : ℝ) 1)
        (_ : 0 < B_α) (_ : HasFiniteDistanceMoment 2 P) {xStar : M}
        (_ : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
        (_ : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
        (_ : HasWeakVCEntropy P (fun u v ↦ dist u v ^ α) xStar
          (powerVarConst α B_α) (2 - 2 / α) A D)
        (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (_ : Δ ≤ Real.exp (-2 * q ^ 2))
        (_ : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
        (_ : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) (xMM : (Fin n → M) → M)
        (_ : ∀ X : Fin n → M, IsRhoGeometricMoM B X (fun u v ↦ dist u v ^ α) ρ (xMM X)),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | dist (xMM X) xStar ≤
          powerMomFactor α ρ ^ (-1 / α) *
            (16 * √(2 * powerVarConst α B_α) / q * (24 * √(A * D) + 2 / √(1 - 2 * q))) *
            frechetStdDev P xStar * √(Real.log (1 / Δ) / n)}) := by
  intro h; obtain ⟨_, _, B, P, _, _, _, _, _, _, _, _, _, xMM, hα, hρ, hBpos, hP2, hxStar,
    hBineq, _, _, hB1, hΔ, hΔle, hq, hk, _, _, hcard, hxMM, hfail, _⟩ :=
    cor_fin_power_mom_counterexample
  exact hfail (h P B hcard hα hρ hBpos hP2 hxStar hBineq hB1 hΔ hΔle hq hk xMM hxMM)

/-- Existential counterexample witness refuting `\label{cor_inf_power_mom}` at `ζ = 1`. -/
theorem cor_inf_power_mom_counterexample :
    ∃ (n k : ℕ) (B : BlockPartition n k) (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (α ρ A ζ B_α Δ q : ℝ) (xStar : ℝ) (xMM : (Fin n → ℝ) → ℝ),
      α ∈ Set.Ioo (1 : ℝ) 2 ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ ζ ∧ ζ = 1 ∧ 0 < B_α ∧
        HasFiniteDistanceMoment 2 P ∧ IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar ∧
        (∀ x : ℝ, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P) ∧
        1 / 2 ≤ powerGeodesicInfGap P α xStar ∧
        HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
          (powerVarConst α B_α) (2 - 2 / α) A ζ ∧
        Δ ∈ Set.Ioo (0 : ℝ) 1 ∧ Δ ≤ Real.exp (-2 * q ^ 2) ∧ q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ∧
        (k : ℝ) = (1 / (2 * q ^ 2)) * Real.log (1 / Δ) ∧ IsUniformBlockPartition B (2 ^ 60) ∧
        (∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ)) ∧
        (∀ X : Fin n → ℝ, IsRhoGeometricMoM B X (fun u v ↦ dist u v ^ α) ρ (xMM X)) ∧
        ¬ (1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → ℝ | dist (xMM X) xStar ≤
          √(powerVarConst α B_α) * powerMomFactor α ρ ^ (-1 / α) *
            (infConvConst A ζ / (q * √(1 - 2 * q))) * frechetStdDev P xStar *
            (Real.log n * √(Real.log (1 / Δ) / n))}) ∧
        ¬ (1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → ℝ | dist (xMM X) xStar ≤
          √2 * (√(powerVarConst α B_α) * powerMomFactor α ρ ^ (-1 / α) *
            (infConvConst A ζ / (q * √(1 - 2 * q)))) * frechetStdDev P xStar *
            (max 1 (Real.log n) * √(Real.log (1 / Δ) / n))}) := by
  let n : ℕ := 1 * 2 ^ 60; let B := canonicalBlockPartition 1 (2 ^ 60)
  let P : Measure ℝ := symThreePointMeasure (1 / 2) (1 / 4); let Δ : ℝ := Real.exp (-(1 / 8 : ℝ))
  let C_inf := √(powerVarConst (3 / 2) (1 / 2)) * powerMomFactor (3 / 2) (1 / 64) ^ (-1 /
    (3 / 2 : ℝ)) * (infConvConst 4 1 / ((1 / 4) * √(1 - 2 * (1 / 4))))
  have hP_eq := symThreePoint_half_quarter_eq
  obtain ⟨hprob, hP2, hxStar, _, hB_ineq, hgap, _, _, hB2, hk_eq, hk_real, hΔ, hΔ_le, hq, _,
    hunif, hcard, _⟩ := powerCounterexample_standing_witness
  rw [hP_eq] at hprob hP2 hxStar hB_ineq hgap hB2
  obtain ⟨_, hR_lt, _⟩ := powerCounterexample_radii_lt_quarter
  have h12 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hMp := powerMomFactor_three_halves_bounds.2
  have hinf := (infConvConst_pos (by norm_num : (0 : ℝ) < 4) one_pos).le
  have hrest : 0 ≤ C_inf * frechetStdDev P 0 := by
    dsimp only [C_inf]; have := frechetStdDev_nonneg P 0; positivity
  have hR_lit_lt : C_inf * frechetStdDev P 0 * (Real.log n * √(Real.log (1 / Δ) / n)) < 1 / 4 := by
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by dsimp [n]; norm_num)
    calc C_inf * frechetStdDev P 0 * (Real.log n * √(Real.log (1 / Δ) / n))
        ≤ 1 * C_inf * frechetStdDev P 0 * (max 1 (Real.log n) * √(Real.log (1 / Δ) / n)) := by
          rw [one_mul]; gcongr; exact le_max_right _ _
      _ ≤ √2 * C_inf * frechetStdDev P 0 * (max 1 (Real.log n) * √(Real.log (1 / Δ) / n)) := by
          gcongr; exact frechetStdDev_nonneg P 0
      _ < 1 / 4 := hR_lt
  exact ⟨n, 1, B, P, hprob, 3 / 2, 1 / 64, 4, 1, 1 / 2, Δ, 1 / 4, 0, powerCounterexampleMM B,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, le_rfl, rfl, by norm_num, hP2, hxStar,
    hB_ineq, hgap, hB2, hΔ, hΔ_le, hq, hk_eq, by simpa only [Nat.cast_one] using hk_real, hunif,
    by simpa only [Nat.cast_one] using hcard, isRhoGeometricMoM_powerCounterexampleMM B,
    powerCounterexample_prob_fail hR_lit_lt, powerCounterexample_prob_fail hR_lt⟩

/-- Formal refutation of `\label{cor_inf_power_mom}`. -/
theorem not_cor_inf_power_mom :
    ¬ (∀ {M : Type} [MetricSpace M] [TopologicalSpace.SeparableSpace M] [TauCeti.IsCATZeroSpace M]
        [MeasurableSpace M] [OpensMeasurableSpace M] (P : Measure M) [IsProbabilityMeasure P]
        {n k : ℕ} (B : BlockPartition n k)
        (_ : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
        {α ρ A ζ B_α Δ q : ℝ} (_ : α ∈ Set.Ioo (1 : ℝ) 2) (_ : ρ ∈ Set.Ioo (0 : ℝ) 1)
        (_ : 1 ≤ ζ) (_ : 0 < B_α) (_ : HasFiniteDistanceMoment 2 P) {xStar : M}
        (_ : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
        (_ : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
        (_ : HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
          (powerVarConst α B_α) (2 - 2 / α) A ζ)
        (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (_ : Δ ≤ Real.exp (-2 * q ^ 2))
        (_ : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
        (_ : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) (xMM : (Fin n → M) → M)
        (_ : ∀ X : Fin n → M, IsRhoGeometricMoM B X (fun u v ↦ dist u v ^ α) ρ (xMM X)),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | dist (xMM X) xStar ≤
          √(powerVarConst α B_α) * powerMomFactor α ρ ^ (-1 / α) *
            (infConvConst A ζ / (q * √(1 - 2 * q))) * frechetStdDev P xStar *
            (if ζ = 1 then Real.log n * √(Real.log (1 / Δ) / n)
              else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ)))}) := by
  intro h; obtain ⟨_, _, B, P, _, _, _, _, ζ, _, _, _, _, xMM, hα, hρ, hζ, hζ1, hBpos, hP2, hxStar,
    hBineq, _, hB2, hΔ, hΔle, hq, hk, _, _, hcard, hxMM, hfail, _⟩ :=
    cor_inf_power_mom_counterexample
  have hconc := h P B hcard hα hρ hζ hBpos hP2 hxStar hBineq hB2 hΔ hΔle hq hk xMM hxMM
  rw [hζ1] at hfail hconc; simp only [↓reduceIte] at hconc; exact hfail hconc

end PowerMoMRefutations

section CaseOneRefutations

private lemma two_le_externalCoveringNumber_of_dist_gt {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {r : ℝ} (hr : 0 ≤ r) {u v : X} (hu : u ∈ S) (hv : v ∈ S) (huv : 2 * r < dist u v)
    (hne : Metric.externalCoveringNumber (Real.toNNReal r) S ≠ ⊤) :
    (2 : ℝ) ≤ ((Metric.externalCoveringNumber (Real.toNNReal r) S).toNat : ℝ) := by
  have hne_uv : u ≠ v := fun h ↦ by rw [h, dist_self] at huv; linarith
  have hsep : Metric.IsSeparated (↑(2 * Real.toNNReal r) : ℝ≥0∞) ({u, v} : Set X) :=
    Metric.IsSeparated.singleton.insert fun y hy _ ↦ by
      rw [Set.mem_singleton_iff.mp hy, edist_dist, ← ENNReal.ofReal_coe_nnreal]; push_cast
      rw [Real.coe_toNNReal r hr]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr huv
  have hle : (2 : ℕ∞) ≤ Metric.externalCoveringNumber (Real.toNNReal r) S :=
    (Set.encard_pair hne_uv).symm.trans_le ((hsep.encard_le_packingNumber
      (Set.pair_subset hu hv)).trans (Metric.packingNumber_two_mul_le_externalCoveringNumber _ _))
  exact_mod_cast (by simpa using ENat.toNat_le_toNat hle hne : 2 ≤ _)

private lemma pi_fin_one_measureReal_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {S : Set (Fin 1 → α)} {A : Set α} (hm : MeasurableSet A)
    (hsub : S ⊆ Function.eval 0 ⁻¹' A) : (Measure.pi fun _ : Fin 1 ↦ P).real S ≤ P.real A :=
  (measureReal_mono hsub).trans_eq (by rw [measureReal_def,
    (measurePreserving_eval (fun _ : Fin 1 ↦ P) 0).measure_preimage hm.nullMeasurableSet,
    measureReal_def])

private lemma blockPartition_one_blocks_zero (B : BlockPartition 1 1) : B.blocks 0 = {0} := by
  ext i; rw [Finset.mem_singleton, Fin.eq_zero i]
  exact ⟨fun _ ↦ rfl, fun _ ↦ by obtain ⟨i₀, hi₀⟩ := B.nonempty 0; rwa [Fin.eq_zero i₀] at hi₀⟩

private lemma defeatsByFraction_fin_one (B : BlockPartition 1 1) (X : Fin 1 → ℝ)
    {η : ℝ → ℝ → ℝ} (h0 : ∀ y, η y y = 0) (hnn : ∀ u v, 0 ≤ η u v) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    DefeatsByFraction B X η ρ (X 0) 0 := by
  rw [defeatsByFraction_iff_nat]
  have h0in : (0 : Fin 1) ∈ Finset.univ.filter fun j : Fin 1 ↦
      blockObjective B X η j (X 0) ≤ ρ * blockObjective B X η j 0 := by
    simp [blockObjective_apply, blockPartition_one_blocks_zero B, h0, mul_nonneg hρ (hnn _ _)]
  have := Finset.card_pos.mpr ⟨0, h0in⟩; omega

private lemma rademacher_real_setup :
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    HasFiniteDistanceMoment 2 P ∧ IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) 0 ∧
      HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) 0 1 1 4 1 ∧
      HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) 0 1 1
        (1 / ProbabilityTheory.sudakovConst ^ 2) 1 ∧
      P.real ({0} : Set ℝ) = 0 ∧ P.real ({(-1 : ℝ), 1}ᶜ) = 0 := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  have hint0 : ∫ y : ℝ, y ∂P = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  have hP2 : HasFiniteDistanceMoment 2 P :=
    hasFiniteDistanceMoment_two_iff.mpr ⟨0, TauCeti.Probability.integrable_rademacherMeasure _⟩
  have hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) 0 := by
    rw [← hint0]; exact hilb_isGeneralFrechetMean_bochnerMean hP2
  have hcompl : P ({(-1 : ℝ), 1}ᶜ) = 0 := by
    rw [measure_compl (Set.toFinite ({(-1 : ℝ), 1} : Set ℝ)).measurableSet (measure_ne_top _ _),
      measure_univ, Set.insert_eq, measure_union (Set.disjoint_singleton.mpr (by norm_num))
        (measurableSet_singleton 1)]
    simp only [P, TauCeti.Probability.rademacherMeasure_singleton]; norm_num
    rw [ENNReal.inv_two_add_inv_two, tsub_self]
  exact ⟨hP2, hxStar, prop_npc_cover_dist_sq hP2 hxStar hasMetricBallEntropy_real_zero,
    by rw [← hint0]; exact prop_hilb_cover_empirical hP2,
    by simp [measureReal_def, TauCeti.Probability.rademacherMeasure_singleton],
    by rw [measureReal_def, hcompl, ENNReal.toReal_zero]⟩

/-- Refutation of the literal constant `1 / (32 * τ ^ 2)` in `\label{prop_hilb_cover}`. -/
theorem not_prop_hilb_cover_literal_const :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [SecondCountableTopology H] [MeasurableSpace H] [OpensMeasurableSpace H]
        (P : Measure H) [IsProbabilityMeasure P] (hP2 : HasFiniteDistanceMoment 2 P)
        (δ τ : ℝ), 0 < δ → 0 < τ → τ ≤ 1 →
        externalCoveringNumber (Real.toNNReal (τ *
          ‖(memLp_frechetEnvelope P hP2 1 1 δ).toLp (frechetEnvelope P 1 1 δ)‖))
          (hilbFunctionClassLp P δ) ≠ ⊤ ∧
        Real.log ((externalCoveringNumber (Real.toNNReal (τ *
          ‖(memLp_frechetEnvelope P hP2 1 1 δ).toLp (frechetEnvelope P 1 1 δ)‖))
          (hilbFunctionClassLp P δ)).toNat : ℝ) ≤ 1 / (32 * τ ^ 2)) ∧
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [SecondCountableTopology H] [MeasurableSpace H] [OpensMeasurableSpace H]
        (P : Measure H) [IsProbabilityMeasure P] (_ : HasFiniteDistanceMoment 2 P)
        (δ : ℝ) (n : ℕ) [NeZero n] (X : Fin n → H) (τ : ℝ),
        0 < δ → 0 < τ → τ ≤ 1 →
        externalCoveringNumber
          (Real.toNNReal (τ * empiricalL2Dist X (frechetEnvelope P 1 1 δ) 0))
          (toEmpiricalL2 X '' frechetFunctionClass P (fun u v ↦ dist u v ^ 2)
            (∫ y, y ∂P) δ) ≠ ⊤ ∧
        Real.log ((externalCoveringNumber
          (Real.toNNReal (τ * empiricalL2Dist X (frechetEnvelope P 1 1 δ) 0))
          (toEmpiricalL2 X '' frechetFunctionClass P (fun u v ↦ dist u v ^ 2)
            (∫ y, y ∂P) δ)).toNat : ℝ) ≤ 1 / (32 * τ ^ 2)) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  obtain ⟨hP2, _, _, _, _, _⟩ := rademacher_real_setup
  have hxStar : ∫ y : ℝ, y ∂P = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  have hH_val : ∀ y : ℝ, y = -1 ∨ y = 1 → frechetEnvelope P 1 1 1 y = 2 := fun y hy ↦ by
    rw [frechetEnvelope_apply, Real.rpow_one, one_mul, Real.sqrt_one, mul_one,
      TauCeti.Probability.integral_rademacherMeasure]
    rcases hy with rfl | rfl <;> simp [Real.dist_eq] <;> norm_num
  have hcd_val (x y : ℝ) : centeredDiff P (fun u v ↦ dist u v ^ 2) 0 x y = -2 * x * y := by
    have h := hilb_centeredDiff_eq hP2 x y; rw [hxStar, Real.inner_apply] at h; linarith
  have hm1_sub : (-1 : ℝ) ∈ frechetSublevel P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) 1 := by
    rw [hilb_frechetSublevel_eq hP2 zero_le_one, hxStar, Metric.mem_closedBall, dist_zero_right]
    norm_num
  have h1_sub : (1 : ℝ) ∈ frechetSublevel P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) 1 := by
    rw [hilb_frechetSublevel_eq hP2 zero_le_one, hxStar, Metric.mem_closedBall, dist_zero_right]
    norm_num
  have hlog2 : 1 / (32 * (1 / 2 : ℝ) ^ 2) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨fun hpop ↦ ?_, fun hemp ↦ ?_⟩
  · obtain ⟨hne, hle⟩ := hpop ℝ P hP2 1 (1 / 2) one_pos (by norm_num) (by norm_num)
    let H_lp := (memLp_frechetEnvelope P hP2 1 1 1).toLp (frechetEnvelope P 1 1 1)
    have hMP_sq : ‖H_lp‖ ^ 2 = 4 := by
      have h1 := MemLp.norm_toLp_sq (memLp_frechetEnvelope P hP2 1 1 1)
      simp only [Real.norm_eq_abs, sq_abs] at h1
      dsimp only [H_lp]; rw [h1, TauCeti.Probability.integral_rademacherMeasure]
      simp_rw [hH_val (-1) (Or.inl rfl), hH_val 1 (Or.inr rfl)]; norm_num
    have hMP : ‖H_lp‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp (by rw [hMP_sq]; norm_num)
    let g₁ := (memLp_centeredDiff_hilb hP2 (1 : ℝ)).toLp
      (centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) 1)
    let g₂ := (memLp_centeredDiff_hilb hP2 (-1 : ℝ)).toLp
      (centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) (-1))
    have hg₁ : g₁ ∈ hilbFunctionClassLp P 1 :=
      (hilbFunctionClassLp_eq_range_toLp hP2 1).symm ▸ ⟨⟨1, h1_sub⟩, rfl⟩
    have hg₂ : g₂ ∈ hilbFunctionClassLp P 1 :=
      (hilbFunctionClassLp_eq_range_toLp hP2 1).symm ▸ ⟨⟨-1, hm1_sub⟩, rfl⟩
    have hdist_sq : dist g₁ g₂ ^ 2 = 16 := by
      rw [dist_eq_norm, ← Lp.integral_norm_sq_eq_norm_sq (g₁ - g₂)]
      have hcongr : ∫ y, ‖(g₁ - g₂) y‖ ^ 2 ∂P = ∫ y, (centeredDiff P (fun u v ↦ dist u v ^ 2)
          0 1 y - centeredDiff P (fun u v ↦ dist u v ^ 2) 0 (-1) y) ^ 2 ∂P := integral_congr_ae (by
        filter_upwards [Lp.coeFn_sub g₁ g₂, (memLp_centeredDiff_hilb hP2 (1 : ℝ)).coeFn_toLp,
          (memLp_centeredDiff_hilb hP2 (-1 : ℝ)).coeFn_toLp] with y hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, hxStar, Real.norm_eq_abs, sq_abs])
      rw [hcongr, TauCeti.Probability.integral_rademacherMeasure]; simp_rw [hcd_val]; norm_num
    have hdist : dist g₁ g₂ = 4 := by nlinarith [dist_nonneg (x := g₁) (y := g₂), hdist_sq]
    exact absurd ((Real.log_le_log zero_lt_two (two_le_externalCoveringNumber_of_dist_gt
      (by rw [hMP]; norm_num) hg₁ hg₂ (by rw [hMP, hdist]; norm_num) hne)).trans hle)
      (not_le.mpr hlog2)
  · let X : Fin 1 → ℝ := fun _ ↦ 1
    obtain ⟨hne, hle⟩ := hemp ℝ P hP2 1 1 X (1 / 2) one_pos (by norm_num) (by norm_num)
    have hMn : empiricalL2Dist X (frechetEnvelope P 1 1 1) 0 = 2 := by
      rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
      simp only [Fin.sum_univ_one, Pi.zero_apply, sub_zero, Nat.cast_one, X, hH_val 1 (Or.inr rfl)]
      rw [show (1 : ℝ)⁻¹ * 2 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    let u₁ := toEmpiricalL2 X (centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) 1)
    let u₂ := toEmpiricalL2 X (centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) (-1))
    have hu₁ : u₁ ∈ toEmpiricalL2 X '' frechetFunctionClass P (fun u v ↦ dist u v ^ 2)
        (∫ y, y ∂P) 1 := ⟨_, mem_frechetFunctionClass.mpr ⟨1, h1_sub, rfl⟩, rfl⟩
    have hu₂ : u₂ ∈ toEmpiricalL2 X '' frechetFunctionClass P (fun u v ↦ dist u v ^ 2)
        (∫ y, y ∂P) 1 := ⟨_, mem_frechetFunctionClass.mpr ⟨-1, hm1_sub, rfl⟩, rfl⟩
    have hdist : dist u₁ u₂ = 4 := by
      dsimp only [u₁, u₂]; rw [dist_toEmpiricalL2, empiricalL2Dist_def, empiricalExpectation_def,
        Fintype.card_fin]; simp only [Fin.sum_univ_one, Nat.cast_one, X, hxStar, hcd_val]
      rw [show (1 : ℝ)⁻¹ * (-2 * 1 * 1 - -2 * -1 * 1) ^ 2 = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    exact absurd ((Real.log_le_log zero_lt_two (two_le_externalCoveringNumber_of_dist_gt
      (by rw [hMn]; norm_num) hu₁ hu₂ (by rw [hMn, hdist]; norm_num) hne)).trans hle)
      (not_le.mpr hlog2)

/-- Refutation of the literal even-`k` breakdown formula in `\label{mom_breakdown}` at `k = 2`. -/
theorem not_mom_breakdown_literal_even :
    breakdownPoint (canonicalBlockPartition 2 1) (fun u v : ℝ ↦ dist u v ^ 2) = 1 / 2 ∧
      (1 / 2 : ℝ) ≠ (Nat.ceil (((2 : ℕ) + 1 : ℝ) / 2) : ℝ) / (2 : ℕ) ∧
      ¬ (∀ {M : Type} [MetricSpace M] [TauCeti.IsCATZeroSpace M] {n k : ℕ}
          (_ : ¬ Bornology.IsBounded (Set.univ : Set M)) (_ : 0 < k) (B : BlockPartition n k),
          breakdownPoint B (fun u v : M ↦ dist u v ^ 2) =
            (Nat.ceil (((k : ℝ) + 1) / 2) : ℝ) / (n : ℝ)) := by
  have hunbdd : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := fun hb ↦ by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hb
    have h := Metric.mem_closedBall.mp (hC (Set.mem_univ (|C| + 1)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; linarith [le_abs_self C]
  have hbd : breakdownPoint (canonicalBlockPartition 2 1) (fun u v : ℝ ↦ dist u v ^ 2) = 1 / 2 := by
    rw [mom_breakdown_eq_ceil_half hunbdd (by norm_num)]; norm_num
  have hneq : (1 / 2 : ℝ) ≠ (Nat.ceil (((2 : ℕ) + 1 : ℝ) / 2) : ℝ) / (2 : ℕ) := by
    rw [show Nat.ceil (((2 : ℕ) + 1 : ℝ) / 2) = 2 by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num]
    norm_num
  exact ⟨hbd, hneq, fun h ↦ hneq (hbd ▸ h hunbdd (by norm_num) (canonicalBlockPartition 2 1))⟩

/-- Refutation of uniqueness in `\label{prop_power_mean_polygon}` at `D = 1`, `m = 2`, `Q = -1`. -/
theorem not_prop_power_mean_polygon_unique :
    ¬ (∀ {D m : ℕ} (Q : Matrix (Fin D) (Fin D) ℝ) (_ : Q.transpose * Q = 1) (_ : 2 ≤ m)
        (_ : ∑ j ∈ Finset.range m, Q ^ j = 0)
        (P : Measure (EuclideanSpace ℝ (Fin D))) [IsProbabilityMeasure P]
        (z : EuclideanSpace ℝ (Fin D))
        (_ : Measure.map (fun y ↦ Q.toEuclideanLin (y - z) + z) P = P)
        (ψ : ℝ → ℝ) (_ : StrictMonoOn ψ (Set.Ici 0)) (_ : ConvexOn ℝ (Set.Ici 0) ψ)
        (x : EuclideanSpace ℝ (Fin D)),
        IsGeneralFrechetMean P (fun u v ↦ ψ (dist u v)) x → x = z) := by
  intro h; let Q : Matrix (Fin 1) (Fin 1) ℝ := -1
  let pNeg : EuclideanSpace ℝ (Fin 1) := !₂[-1]; let pPos : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac pNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac pPos
  have : IsProbabilityMeasure P := ⟨by
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hg_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ Q.toEuclideanLin (y - 0) + 0) :=
    ((Q.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).add continuous_const).measurable
  have hP_inv : Measure.map (fun y ↦ Q.toEuclideanLin (y - 0) + 0) P = P := by
    rw [Measure.map_add _ _ hg_meas, Measure.map_smul _ hg_meas.aemeasurable,
      Measure.map_smul _ hg_meas.aemeasurable, Measure.map_dirac pNeg, Measure.map_dirac pPos,
      show Q.toEuclideanLin (pNeg - 0) + 0 = pPos by ext i; fin_cases i; simp [Q, pNeg, pPos],
      show Q.toEuclideanLin (pPos - 0) + 0 = pNeg by ext i; fin_cases i; simp [Q, pNeg, pPos],
      add_comm]
  have hmean : IsGeneralFrechetMean P (fun u v ↦ id (dist u v)) pPos := by
    refine isGeneralFrechetMean_iff.mpr ⟨fun _ ↦ ((integrable_dirac (by simp)).smul_measure
        (by norm_num)).add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      fun w ↦ ?_⟩
    have heval (u : EuclideanSpace ℝ (Fin 1)) : frechetObjective P (fun a b ↦ id (dist a b)) u =
        (1 / 2 : ℝ) * dist u pNeg + (1 / 2 : ℝ) * dist u pPos := by
      rw [frechetObjective_apply, integral_add_measure
          ((integrable_dirac (by simp)).smul_measure (by norm_num))
          ((integrable_dirac (by simp)).smul_measure (by norm_num)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [smul_eq_mul]
    have hp : dist pNeg pPos = 2 := by
      rw [EuclideanSpace.dist_eq]; simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, Real.dist_eq, pNeg, pPos, Matrix.cons_val_zero]
      rw [show (|-1 - 1| : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have htri : (2 : ℝ) ≤ dist w pNeg + dist w pPos := by linarith [dist_triangle_left pNeg pPos w]
    rw [heval pPos, heval w, dist_self, mul_zero, add_zero, dist_comm pPos pNeg, hp]; linarith
  have hne : pPos ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0; simp [pPos] at this
  exact hne (h Q (by simp [Q]) le_rfl (by simp [Finset.sum_range_succ, Q]) P 0 hP_inv id
    strictMonoOn_id (convexOn_id (convex_Ici 0)) pPos hmean)

/-- Refutation of the peeling supremum identity
`sSup_{δ ≥ τ} δ⁻¹ b_n(δ, Δ^(δ/τ)) = τ⁻¹ b_n(τ, Δ)`. -/
theorem not_peeling_sup_eq_div {K σ_X A D Δ τ β : ℝ} {n : ℕ} (hK : 0 < K) (hσ : 0 < σ_X)
    (hA : 0 < A) (hD : 0 < D) (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hτ : 0 < τ) (hn : 0 < n)
    (_hβ : β ∈ Set.Ioo (0 : ℝ) 2) :
    let f : ℝ → ℝ := fun δ ↦
      δ⁻¹ * (32 * √(K * σ_X ^ 2 * δ ^ β / n) * (24 * √(A * D) + √(2 / Δ ^ (δ / τ))))
    ¬ BddAbove (f '' Set.Ici τ) ∧
      sSup (f '' Set.Ici τ) ≠
        τ⁻¹ * (32 * √(K * σ_X ^ 2 * τ ^ β / n) * (24 * √(A * D) + √(2 / Δ))) := by
  intro f; have hΔ_pos := hΔ.1; let ε : ℝ := 1 / Δ - 1
  have hε : 0 < ε := sub_pos.mpr ((one_lt_div hΔ_pos).mpr hΔ.2)
  let C : ℝ := 32 * √(K * σ_X ^ 2 * τ ^ β / n) * √2 / (2 * τ); have hC : 0 < C := by positivity
  have hunbdd : ¬ BddAbove (f '' Set.Ici τ) := by
    rintro ⟨B, hB⟩; let k : ℕ := Nat.ceil (max B 0 / (C * (ε ^ 2 / 4))) + 2
    have hk_gt : max B 0 / (C * (ε ^ 2 / 4)) < ((k : ℝ) - 1) := by
      have := Nat.le_ceil (max B 0 / (C * (ε ^ 2 / 4))); simp only [k, Nat.cast_add]; linarith
    let δ : ℝ := (2 * k : ℕ) * τ
    have hδ_mem : δ ∈ Set.Ici τ := Set.mem_Ici.mpr (le_mul_of_one_le_left hτ.le
      (by exact_mod_cast (by omega : 1 ≤ 2 * k)))
    have hsqrt_inv : √(2 / Δ ^ (δ / τ)) = √2 * (1 + ε) ^ k := by
      have hpow : Δ ^ (δ / τ) = (Δ ^ k) ^ 2 := by
        rw [show δ / τ = ((2 * k : ℕ) : ℝ) by dsimp only [δ]; field_simp [hτ.ne'],
          Real.rpow_natCast, mul_comm 2 k, pow_mul]
      rw [hpow, Real.sqrt_div zero_le_two, Real.sqrt_sq (pow_nonneg hΔ_pos.le k),
        div_eq_mul_inv, ← inv_pow, show (1 + ε) = Δ⁻¹ by simp [ε, one_div]]
    have hbinom : ((k.choose 2 : ℕ) : ℝ) * ε ^ 2 ≤ (1 + ε) ^ k := by
      rw [add_comm 1 ε, add_pow]
      have hsub := Finset.single_le_sum (f := fun j ↦ ε ^ j * 1 ^ (k - j) * (k.choose j : ℝ))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 2 < k + 1))
      rw [one_pow, mul_one, mul_comm] at hsub; exact hsub
    have hchoose : ((k - 1 : ℕ) : ℝ) * (k : ℝ) / 4 ≤ ((k.choose 2 : ℕ) : ℝ) / 2 := by
      rw [Nat.choose_two_right]
      have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
        obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd k
        · rw [hm, show (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) by ring,
            Nat.mul_div_right _ zero_lt_two]; push_cast; ring
        · rw [hm, Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
            Nat.mul_div_right _ zero_lt_two]; push_cast; ring
      linarith
    have hk_posR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hsqrt_δ : √(K * σ_X ^ 2 * τ ^ β / n) ≤ √(K * σ_X ^ 2 * δ ^ β / n) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hτ.le hδ_mem _hβ.1.le) (by positivity)) (Nat.cast_nonneg _))
    have hterm_ge : √2 * (1 + ε) ^ k ≤ 24 * √(A * D) + √(2 / Δ ^ (δ / τ)) := by
      rw [hsqrt_inv]; linarith [Real.sqrt_nonneg (A * D)]
    have hfk_ge : C * (k : ℝ)⁻¹ * (k.choose 2 : ℝ) * ε ^ 2 ≤ f δ := calc
      C * (k : ℝ)⁻¹ * (k.choose 2 : ℝ) * ε ^ 2
          = δ⁻¹ * (32 * √(K * σ_X ^ 2 * τ ^ β / n) * (√2 * ((k.choose 2 : ℕ) : ℝ) * ε ^ 2)) := by
            dsimp only [C, δ]; push_cast; field_simp [hτ.ne', hk_posR.ne']
      _ ≤ δ⁻¹ * (32 * √(K * σ_X ^ 2 * δ ^ β / n) * (√2 * (1 + ε) ^ k)) := by
          have : √2 * ((k.choose 2 : ℕ) : ℝ) * ε ^ 2 ≤ √2 * (1 + ε) ^ k := by
            nlinarith [Real.sqrt_nonneg 2]
          have : 0 ≤ (δ⁻¹ : ℝ) := inv_nonneg.mpr (hτ.le.trans hδ_mem); gcongr
      _ ≤ f δ := by dsimp only [f]; gcongr
    have hch2 : ((k : ℝ) - 1) / 4 ≤ (k : ℝ)⁻¹ * (k.choose 2 : ℝ) := by
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [← hkm1, ← div_eq_inv_mul, le_div_iff₀ hk_posR]; linarith
    have hlow : C * ((k : ℝ) - 1) * (ε ^ 2 / 4) ≤ f δ := by
      have h1 : ((k : ℝ) - 1) * (ε ^ 2 / 4) ≤ (k : ℝ)⁻¹ * (k.choose 2 : ℝ) * ε ^ 2 := by
        nlinarith [sq_nonneg ε]
      exact (by nlinarith [hC.le] : C * ((k : ℝ) - 1) * (ε ^ 2 / 4) ≤ _).trans hfk_ge
    have hgtB : B < f δ := by
      have h' := (div_lt_iff₀ (mul_pos hC (by positivity : 0 < ε ^ 2 / 4))).mp hk_gt
      exact (le_max_left B 0).trans_lt ((by linarith : max B 0 < _).trans_le hlow)
    exact absurd (hB ⟨δ, hδ_mem, rfl⟩) (not_le.mpr hgtB)
  refine ⟨hunbdd, ?_⟩; rw [Real.sSup_of_not_bddAbove hunbdd]; exact ne_of_lt (by positivity)

/-- Refutation of `\label{thm_inf_conv}` with unclipped `Real.log n / √n` at `n = 1`. -/
theorem not_thm_inf_conv_unclipped_log_n_one :
    ¬ (∃ C : ℝ, ∀ {M : Type} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
        [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
        (P : Measure M) [IsProbabilityMeasure P] {η l : M → M → ℝ} {xStar : M}
        {K β A : ℝ} (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
        (_ : HasVarianceInequality P η l xStar K β) (_ : β ≤ 1)
        (_ : IsGeneralFrechetMean P η xStar) (_ : HasCurvatureEntropy P η xStar K β A 1)
        (_ : ∀ x : M, Measurable (η x))
        {n : ℕ} [NeZero n] {Δ : ℝ} (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
        (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
          K ^ (1 / (2 - β)) * (C * (Real.log (n : ℝ) / √(n : ℝ)) *
            (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))}) := by
  rintro ⟨C, h⟩; let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  obtain ⟨hP2, hxStar, _, hB2, hP0, _⟩ := rademacher_real_setup
  obtain ⟨hA1, hA2, hm⟩ := dist_sq_catZero_setup hxStar
  have hx1 : ∀ X : Fin 1 → ℝ, IsEmpiricalFrechetMean X (fun u v ↦ dist u v ^ 2) (X 0) :=
    fun X ↦ isEmpiricalFrechetMean_iff.mpr fun x ↦ by
      simp [empiricalFrechetObjective_apply, empiricalExpectation_def]
  have hconc := h P hP2 hA1 hA2 le_rfl hxStar hB2 hm (n := 1) (Δ := 1 / 4)
    ⟨by norm_num, by norm_num⟩ (fun X ↦ X 0) hx1
  rw [Nat.cast_one, Real.log_one, zero_div, mul_zero, zero_mul,
    Real.zero_rpow (by norm_num : (1 : ℝ) / (2 - 1) ≠ 0), mul_zero] at hconc
  have hle := pi_fin_one_measureReal_le P (measurableSet_singleton 0) (fun X hX ↦ by
    rw [Set.mem_preimage, Set.mem_singleton_iff]; exact dist_le_zero.mp hX)
    (S := {X : Fin 1 → ℝ | dist (X 0) 0 ≤ 0})
  linarith

/-- Refutation of `\label{thm_inf_mom}` and `\label{cor_inf_mom}` with unclipped `log n`
at `n = 1`. -/
theorem not_thm_inf_mom_unclipped_log_n_one :
    ¬ (∃ c : ℝ, ∀ {M : Type} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
        [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
        (P : Measure M) [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
        (_ : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
        {A Δ q : ℝ} (_ : HasFiniteDistanceMoment 2 P) {xStar : M}
        (_ : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
        (_ : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A 1)
        (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (_ : Δ ≤ Real.exp (-2 * q ^ 2))
        (_ : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
        (_ : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | ∀ x : M,
          c * (1 / (q * √(1 - 2 * q))) * frechetStdDev P xStar *
              (Real.log n * √(Real.log (1 / Δ) / n)) < dist x xStar →
            Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
              ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar}) := by
  rintro ⟨c, h⟩; let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let B : BlockPartition 1 1 := canonicalBlockPartition 1 1; let Δ : ℝ := Real.exp (-(1 / 8 : ℝ))
  obtain ⟨hP2, hxStar, _, hB2, hP0, _⟩ := rademacher_real_setup
  obtain ⟨hΔ, hΔle, _, hk_eq, _⟩ := exp_neg_eighth_props
  have hcard : ∀ j : Fin 1, ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ ((B.blocks j).card : ℝ) := by
    simpa only [one_mul] using
      uniform_card_ge_div one_pos (isUniformBlockPartition_canonicalBlockPartition 1 1)
  have hconc := h P B hcard hP2 hxStar hB2 hΔ hΔle ⟨by norm_num, by norm_num⟩ hk_eq
  rw [Nat.cast_one, Real.log_one, zero_mul, mul_zero] at hconc
  have hsub : {X : Fin 1 → ℝ | ∀ x : ℝ, 0 < dist x 0 →
      Defeats B X (fun u v ↦ dist u v ^ 2) 0 x ∧ ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x 0} ⊆
      Function.eval 0 ⁻¹' ({0} : Set ℝ) := fun X hX ↦ by
    by_contra h0; rw [Set.mem_preimage, Set.mem_singleton_iff] at h0
    exact (hX (X 0) (dist_pos.mpr h0)).2 ((defeats_def B X _ (X 0) 0).symm ▸
      defeatsByFraction_fin_one B X (fun _ ↦ by simp) (fun _ _ ↦ sq_nonneg _) zero_le_one)
  have hle := pi_fin_one_measureReal_le P (measurableSet_singleton 0) hsub
  linarith [hΔ.2]

/-- Refutation of `\label{thm_inf_power_mom}` with unclipped `Real.log n` at `ζ = 1, n = 1`. -/
theorem not_thm_inf_power_mom_unclipped_log_n_one :
    ¬ (∃ c : ℝ, ∀ {M : Type} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
        [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
        (P : Measure M) [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
        (_ : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
        {α ρ A B_α Δ q : ℝ} (_ : α ∈ Set.Ioo (1 : ℝ) 2) (_ : ρ ∈ Set.Ioo (0 : ℝ) 1)
        (_ : 0 < B_α) (_ : HasFiniteDistanceMoment 2 P) {xStar : M}
        (_ : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
        (_ : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P)
        (_ : HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
          (powerVarConst α B_α) (2 - 2 / α) A 1)
        (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (_ : Δ ≤ Real.exp (-2 * q ^ 2))
        (_ : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
        (_ : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | ∀ x : M,
          √(powerVarConst α B_α) * powerMomFactor α ρ ^ (-1 / α) * (c / (q * √(1 - 2 * q))) *
              (Real.log n / (n : ℝ) ^ (1 / 2 : ℝ)) * frechetStdDev P xStar *
              √(Real.log (1 / Δ)) < dist x xStar →
            DefeatsByFraction B X (fun u v ↦ dist u v ^ α) (1 / ρ) xStar x ∧
              ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ α) ρ x xStar}) := by
  rintro ⟨c, h⟩; let P : Measure ℝ := symThreePointMeasure (1 / 10) (9 / 20)
  let B : BlockPartition 1 1 := canonicalBlockPartition 1 1; let Δ : ℝ := Real.exp (-(1 / 8 : ℝ))
  obtain ⟨hprob, hP2, _, hB_ineq, hxStar, _, hB1⟩ :=
    symThreePoint_power_setup (a := 1 / 10) (b := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hΔ, hΔle, h89, hk_eq, _⟩ := exp_neg_eighth_props
  have hcard : ∀ j : Fin 1, ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ ((B.blocks j).card : ℝ) := by
    simpa only [one_mul] using
      uniform_card_ge_div one_pos (isUniformBlockPartition_canonicalBlockPartition 1 1)
  have hconc := h P B hcard (α := 3 / 2) (ρ := 1 / 64) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num) hP2 hxStar hB_ineq
    (hasCurvatureEntropy_four_one_of_weakVC hB1) hΔ hΔle ⟨by norm_num, by norm_num⟩ hk_eq
  rw [Nat.cast_one, Real.log_one, zero_div, mul_zero, zero_mul, zero_mul] at hconc
  have hsub : {X : Fin 1 → ℝ | ∀ x : ℝ, 0 < dist x 0 →
      DefeatsByFraction B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) (1 / (1 / 64)) 0 x ∧
      ¬ DefeatsByFraction B X (fun u v ↦ dist u v ^ (3 / 2 : ℝ)) (1 / 64) x 0} ⊆
      Function.eval 0 ⁻¹' ({0} : Set ℝ) := fun X hX ↦ by
    by_contra h0; rw [Set.mem_preimage, Set.mem_singleton_iff] at h0
    exact (hX (X 0) (dist_pos.mpr h0)).2 (defeatsByFraction_fin_one B X
      (fun y ↦ by simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)])
      (fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) (by norm_num))
  have hle := pi_fin_one_measureReal_le P (measurableSet_singleton 0) hsub
  have hP0 : P.real ({0} : Set ℝ) = 1 / 10 := by
    have hm : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
    dsimp only [P]; rw [measureReal_def, symThreePointMeasure, add_apply, add_apply, smul_apply,
      smul_apply, smul_apply, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
      Measure.dirac_apply' _ hm, Set.indicator_of_mem (Set.mem_singleton 0),
      Set.indicator_of_notMem (by norm_num : (-1 : ℝ) ∉ ({0} : Set ℝ)),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({0} : Set ℝ))]
    simp
  linarith

/-- Refutation of `\label{thm_fin_mom}` and `\label{cor_fin_mom}` without `Δ ≤ exp (-2 q ^ 2)`. -/
theorem not_thm_fin_mom_without_delta_upper :
    ¬ (∀ {M : Type} [MetricSpace M] [TopologicalSpace.SeparableSpace M] [TauCeti.IsCATZeroSpace M]
        [MeasurableSpace M] [OpensMeasurableSpace M] (P : Measure M) [IsProbabilityMeasure P]
        {n k : ℕ} (B : BlockPartition n k)
        (_ : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
        {A D Δ q : ℝ} (_ : HasFiniteDistanceMoment 2 P) {xStar : M}
        (_ : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
        (_ : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
        (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (_ : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
        (_ : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | ∀ x : M,
          momFinConst A D q * frechetStdDev P xStar * √(Real.log (1 / Δ) / n) <
            dist x xStar →
          Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
            ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar}) ∧
    ¬ (∀ {M : Type} [MetricSpace M] [TopologicalSpace.SeparableSpace M] [TauCeti.IsCATZeroSpace M]
        [MeasurableSpace M] [OpensMeasurableSpace M] (P : Measure M) [IsProbabilityMeasure P]
        {n k : ℕ} (B : BlockPartition n k)
        (_ : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
        {A D Δ q : ℝ} (_ : HasFiniteDistanceMoment 2 P) {xStar : M}
        (_ : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
        (_ : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
        (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (_ : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
        (_ : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) (xMM : (Fin n → M) → M)
        (_ : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X)),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | dist (xMM X) xStar ≤
          momFinConst A D q * frechetStdDev P xStar * √(Real.log (1 / Δ) / n)}) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let B : BlockPartition 1 1 := canonicalBlockPartition 1 1
  let Δ : ℝ := Real.exp (-(1 / (10 : ℝ) ^ 10))
  obtain ⟨hP2, hxStar, hB1, _, _, hPcompl⟩ := rademacher_real_setup
  have hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hk_eq : (1 : ℕ) = ⌈(1 / (2 * (1 / 4 : ℝ) ^ 2)) * Real.log (1 / Δ)⌉₊ := by
    rw [one_div (Real.exp _), Real.log_inv, Real.log_exp]; norm_num
    rw [eq_comm, Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hcard : ∀ j : Fin 1, ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ ((B.blocks j).card : ℝ) := by
    simpa only [one_mul] using
      uniform_card_ge_div one_pos (isUniformBlockPartition_canonicalBlockPartition 1 1)
  have hR_lt : momFinConst 4 1 (1 / 4) * frechetStdDev P 0 *
      √(Real.log (1 / Δ) / (1 : ℕ)) < 1 := by
    have hσ : frechetStdDev P 0 = 1 := by
      rw [frechetStdDev_def, frechetVariance_def, TauCeti.Probability.integral_rademacherMeasure]
      simp [Real.dist_eq]; norm_num
    have hC_nn : 0 ≤ momFinConst 4 1 (1 / 4) := by rw [momFinConst_def]; positivity
    have hC_le : momFinConst 4 1 (1 / 4) ≤ 13312 := by
      rw [momFinConst_def, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
        show 1 - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hsqrt2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have : 24 * (2 : ℝ) + 2 * √2 ≤ 52 := by linarith
      have h2s : (2 : ℝ) / (1 / √2) = 2 * √2 := by rw [div_div_eq_mul_div, div_one]
      calc 32 * √2 / (1 / 4) * (24 * 2 + 2 / (1 / √2))
          = 32 * √2 / (1 / 4) * (24 * 2 + 2 * √2) := by rw [h2s]
        _ ≤ 32 * 2 / (1 / 4) * 52 := by gcongr
        _ = 13312 := by norm_num
    have hlog_eq : √(Real.log (1 / Δ) / (1 : ℕ)) = 1 / (10 : ℝ) ^ 5 := by
      rw [one_div (Real.exp _), Real.log_inv, Real.log_exp, Nat.cast_one, div_one, neg_neg,
        show (1 / (10 : ℝ) ^ 10 : ℝ) = (1 / (10 : ℝ) ^ 5) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
    rw [hσ, mul_one, hlog_eq]
    exact (mul_le_mul_of_nonneg_right hC_le (by positivity)).trans_lt (by norm_num)
  have hP_null : (Measure.pi fun _ : Fin 1 ↦ P).real {X : Fin 1 → ℝ | X 0 ≠ -1 ∧ X 0 ≠ 1} = 0 := by
    have hle := pi_fin_one_measureReal_le P
      (Set.toFinite ({(-1 : ℝ), 1} : Set ℝ)).measurableSet.compl (fun X hX ↦ by simp_all)
      (S := {X : Fin 1 → ℝ | X 0 ≠ -1 ∧ X 0 ≠ 1})
    linarith [measureReal_nonneg (μ := Measure.pi fun _ : Fin 1 ↦ P)
      (s := {X : Fin 1 → ℝ | X 0 ≠ -1 ∧ X 0 ≠ 1})]
  refine ⟨fun hthm ↦ ?_, fun hcor ↦ ?_⟩
  · have hconc := hthm P B hcard hP2 hxStar hB1 hΔ ⟨by norm_num, by norm_num⟩ hk_eq
    have hsub : {X : Fin 1 → ℝ | ∀ x : ℝ, momFinConst 4 1 (1 / 4) * frechetStdDev P 0 *
        √(Real.log (1 / Δ) / 1) < dist x 0 → Defeats B X (fun u v ↦ dist u v ^ 2) 0 x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x 0} ⊆ {X : Fin 1 → ℝ | X 0 ≠ -1 ∧ X 0 ≠ 1} :=
      fun X hX ↦ by
        have hdist1 : ∀ y : ℝ, y = -1 ∨ y = 1 → dist y 0 = 1 := fun y hy ↦ by
          rcases hy with rfl | rfl <;> simp
        have hdef : Defeats B X (fun u v ↦ dist u v ^ 2) (X 0) 0 := (defeats_def B X _ (X 0) 0).symm
          ▸ defeatsByFraction_fin_one B X (fun _ ↦ by simp) (fun _ _ ↦ sq_nonneg _) zero_le_one
        rw [Nat.cast_one] at hR_lt
        exact ⟨fun h1 ↦ (hX (-1) (by rw [hdist1 (-1) (Or.inl rfl)]; exact hR_lt)).2 (h1 ▸ hdef),
          fun h1 ↦ (hX 1 (by rw [hdist1 1 (Or.inr rfl)]; exact hR_lt)).2 (h1 ▸ hdef)⟩
    linarith [(measureReal_mono (μ := Measure.pi fun _ : Fin 1 ↦ P) hsub).trans_eq hP_null, hΔ.2]
  · let xMM : (Fin 1 → ℝ) → ℝ := fun X ↦ X 0
    have hxMM : ∀ X : Fin 1 → ℝ, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X) := fun X ↦ by
      refine (isGeometricMoM_iff_forall_le_of_isBounded fun z ↦
        isBounded_defeatingRegion_dist_sq B X one_pos 1 z).mpr fun x ↦ ?_
      have hr0 : defeatingRadius B X (fun u v ↦ dist u v ^ 2) 1 (X 0) = 0 := by
        have heq : (fun u v : ℝ ↦ dist u v ^ (2 : ℝ)) = fun u v ↦ dist u v ^ 2 := by
          ext u v; exact Real.rpow_two (dist u v)
        rw [← heq]; refine defeatingRadius_one_block_eq_zero B X zero_lt_two fun a hle ↦ ?_
        simp only [heq, blockObjective_apply, blockPartition_one_blocks_zero B,
          Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton, dist_self,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
        exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      rw [show xMM X = X 0 by rfl, hr0]; exact defeatingRadius_nonneg B X _ 1 x
    have hconc := hcor P B hcard hP2 hxStar hB1 hΔ ⟨by norm_num, by norm_num⟩ hk_eq xMM hxMM
    have hsub : {X : Fin 1 → ℝ | dist (xMM X) 0 ≤ momFinConst 4 1 (1 / 4) *
        frechetStdDev P 0 * √(Real.log (1 / Δ) / 1)} ⊆
        {X : Fin 1 → ℝ | X 0 ≠ -1 ∧ X 0 ≠ 1} := fun X hX ↦ by
      rw [Set.mem_ofPred_eq] at hX; rw [Nat.cast_one] at hR_lt
      have hm1 : dist (-1 : ℝ) 0 = 1 := by simp
      have hp1 : dist (1 : ℝ) 0 = 1 := by simp
      exact ⟨fun h1 ↦ by rw [show xMM X = X 0 by rfl, h1, hm1] at hX; linarith,
        fun h1 ↦ by rw [show xMM X = X 0 by rfl, h1, hp1] at hX; linarith⟩
    linarith [(measureReal_mono (μ := Measure.pi fun _ : Fin 1 ↦ P) hsub).trans_eq hP_null, hΔ.2]

/-- Ceiling discrepancy (`2 * ε_q > R_q`) at `q = 1 / 4`, `Δ = exp (-3 / 16)`. -/
theorem not_two_eps_le_mom_radius_of_ceil {A D σ_X : ℝ} {n : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hσ : 0 < σ_X) (hn : 0 < n) :
    let q : ℝ := 1 / 4; let Δ : ℝ := Real.exp (-(3 / 16 : ℝ))
    let k : ℕ := ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊
    let eps_q : ℝ := 32 * √((k : ℝ) * σ_X ^ 2 / n) * (24 * √(A * D) + 2 / √(1 - 2 * q))
    let R_q : ℝ := momFinConst A D q * σ_X * √(Real.log (1 / Δ) / n)
    k = 2 ∧ (1 / (2 * q ^ 2)) * Real.log (1 / Δ) < (k : ℝ) ∧ R_q < 2 * eps_q := by
  dsimp only
  have hlog : (1 / (2 * (1 / 4 : ℝ) ^ 2)) * Real.log (1 / Real.exp (-(3 / 16 : ℝ))) = 3 / 2 := by
    rw [one_div (Real.exp _), Real.log_inv, Real.log_exp]; norm_num
  have hk2 : ⌈(1 / (2 * (1 / 4 : ℝ) ^ 2)) * Real.log (1 / Real.exp (-(3 / 16 : ℝ)))⌉₊ = 2 := by
    rw [hlog, Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hfac_pos : 0 < 24 * √(A * D) + 2 / √(1 - 2 * (1 / 4 : ℝ)) := by norm_num; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_lt : √(3 : ℝ) < √4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hRq_eq : momFinConst A D (1 / 4) * σ_X * √(Real.log (1 / Real.exp (-(3 / 16 : ℝ))) / n) =
      32 * √2 * (√3 / √n) * σ_X * (24 * √(A * D) + 2 / √(1 - 2 * (1 / 4))) := by
    rw [momFinConst_def, one_div (Real.exp _), Real.log_inv, Real.log_exp, neg_neg,
      show (3 / 16 : ℝ) / n = (3 / n) / (4 : ℝ) ^ 2 by ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_div (by norm_num)]; ring
  have h2eps_eq : 2 * (32 * √((⌈(1 / (2 * (1 / 4 : ℝ) ^ 2)) *
        Real.log (1 / Real.exp (-(3 / 16 : ℝ)))⌉₊ : ℝ) * σ_X ^ 2 / n) *
        (24 * √(A * D) + 2 / √(1 - 2 * (1 / 4)))) =
      32 * √2 * (√4 / √n) * σ_X * (24 * √(A * D) + 2 / √(1 - 2 * (1 / 4))) := by
    rw [hk2, Nat.cast_ofNat, show (2 : ℝ) * σ_X ^ 2 / n = (2 / n) * σ_X ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, Real.sqrt_div zero_le_two,
      show (√4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]; ring
  refine ⟨hk2, by rw [hk2, hlog]; norm_num, by rw [hRq_eq, h2eps_eq]; gcongr⟩

/-- Refutation of the literal $1 \le l \le p$ statement of Supplementary Lemma S.1
(`\label{Lemma1}`, `Med-Mean-arXiv.tex:1714-1727`) under $\mathbb{E}[H^p] \le M^p$ when
$1 \le p < 2$: at $p = l = 1$, $M = 2$, $\varepsilon = 1$ on `Bool` with
$P(\mathrm{true}) = 1 / 1000000$, $n = 100000$, $\mathcal{F} = \{0, g\}$,
$g(\mathrm{true}) = -999999$, $g(\mathrm{false}) = 1$ ($\mathbb{E}[g] = 0$), and $H = |g|$
($\mathbb{E}[H] = 1999998 / 1000000 \le 2$), we have $\mathbb{E}[Z] \le 1$ and tail probability
$\ge 1 / 11$ whereas $\Gamma(1/2)\sqrt{32/100000} \cdot 2 < 2/25 < 1/11$. -/
theorem not_lemma1_memLp_p_lt_two :
    ¬ (∀ {α : Type} [MeasurableSpace α] {κ : Type} [Fintype κ] [Nonempty κ]
        (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (_ : ℱ.Nonempty)
        (_ : ℱ.Countable) (_ : ∀ f ∈ ℱ, Measurable f) (_ : ∀ f ∈ ℱ, ∫ a, f a ∂P = 0)
        {H : α → ℝ} (_ : Measurable H) (_ : ∀ a, 0 ≤ H a)
        (_ : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) {l p M ε : ℝ} (_ : 1 ≤ l) (_ : l ≤ p) (_ : 0 < M)
        (_ : MemLp H (ENNReal.ofReal p) P) (_ : ∫ a, H a ^ p ∂P ≤ M ^ p) (_ : 0 < ε),
        (Measure.pi fun _ : κ ↦ P).real
          {x | 4 * ∫ y, sSup ((fun f ↦ ∫ a, f a ∂P - empiricalExpectation y f) '' ℱ)
              ∂Measure.pi (fun _ : κ ↦ P) + ε ≤
            sSup ((fun f ↦ ∫ a, f a ∂P - empiricalExpectation x f) '' ℱ)} ≤
          l * Real.Gamma (l / 2) * (√(32 / (Fintype.card κ : ℝ)) * M / ε) ^ l) := by
  intro hlem
  let n : ℕ := 100000; let q : ℝ := 1 / 1000000
  have : Nonempty (Fin n) := ⟨⟨0, by decide⟩⟩
  let P : Measure Bool :=
    ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false
  have ⟨hq0, hq1⟩ : 0 ≤ q ∧ 0 ≤ 1 - q := by norm_num [q]
  have : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, ← ENNReal.ofReal_add hq0 hq1]
    norm_num [q]⟩
  have hPint (φ : Bool → ℝ) : ∫ b, φ b ∂P = q * φ true + (1 - q) * φ false := by
    have hi (b : Bool) (c : ℝ) : Integrable φ (ENNReal.ofReal c • Measure.dirac b) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    dsimp only [P]; rw [integral_add_measure (hi true q) (hi false (1 - q)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal hq1]; simp only [smul_eq_mul]
  let g : Bool → ℝ := fun b ↦ if b then -999999 else 1
  let H : Bool → ℝ := fun b ↦ |g b|; let ℱ : Set (Bool → ℝ) := {0, g}
  have hg_int0 : ∫ b, g b ∂P = 0 := by
    rw [hPint]; simp only [g, ↓reduceIte, Bool.false_eq_true]; norm_num [q]
  have hH_Lp : MemLp H (ENNReal.ofReal 1) P := MemLp.of_bound
    (measurable_of_finite H).aestronglyMeasurable 999999
    (Eventually.of_forall fun b ↦ by cases b <;> simp [H, g])
  have hH_int_le : ∫ b, H b ^ (1 : ℝ) ∂P ≤ (2 : ℝ) ^ (1 : ℝ) := by
    simp_rw [Real.rpow_one]; rw [hPint]; simp only [H, g, ↓reduceIte, Bool.false_eq_true]
    norm_num [q]
  have hbound := hlem (κ := Fin n) P (Set.insert_nonempty 0 {g})
    ((Set.countable_singleton g).insert 0) (fun _ _ ↦ measurable_of_finite _)
    (by rintro f (rfl | rfl); exacts [by simp, hg_int0]) (measurable_of_finite H)
    (fun b ↦ abs_nonneg (g b)) (by rintro f (rfl | rfl) b; exacts [by simp [H], le_rfl])
    (l := 1) (p := 1) (M := 2) (ε := 1) le_rfl le_rfl zero_lt_two hH_Lp hH_int_le one_pos
  let μ_n : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ P
  let Z : (Fin n → Bool) → ℝ :=
    fun x ↦ sSup ((fun f ↦ ∫ b, f b ∂P - empiricalExpectation x f) '' ℱ)
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hZ_eq (x : Fin n → Bool) : Z x = max 0 (-empiricalExpectation x g) := by
    dsimp only [Z, ℱ]; rw [Set.image_pair, show (∫ b, (0 : Bool → ℝ) b ∂P) = 0 by simp,
      empiricalExpectation_zero, sub_zero, hg_int0, zero_sub, csSup_pair]
  have hg_eq : g = fun b ↦ 1 - 1000000 * ind b := by
    ext b; cases b <;> simp [g, ind]; norm_num
  have hneg_emp (x : Fin n → Bool) :
      -empiricalExpectation x g = 10 * ∑ i : Fin n, ind (x i) - 1 := by
    rw [hg_eq, empiricalExpectation_sub, empiricalExpectation_const, empiricalExpectation_const_mul,
      empiricalExpectation_def, Fintype.card_fin]; norm_num [n]; ring
  have hind_nn (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]
  have hZ_le (x : Fin n → Bool) : Z x ≤ 10 * ∑ i : Fin n, ind (x i) := by
    rw [hZ_eq, hneg_emp]
    exact max_le (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hind_nn (x i)))
      (by linarith)
  have hind_int : Integrable ind P :=
    (MemLp.of_bound (measurable_of_finite ind).aestronglyMeasurable
      1 (Eventually.of_forall fun b ↦ by cases b <;> simp [ind])).integrable le_rfl
  have hmaj_fun : (fun y : Fin n → Bool ↦ 10 * ∑ i : Fin n, ind (y i)) =
      fun y ↦ 1000000 * empiricalExpectation y ind := funext fun y ↦ by
    rw [empiricalExpectation_def, Fintype.card_fin]; norm_num [n]; ring
  have hmaj_int : Integrable (fun y : Fin n → Bool ↦ 10 * ∑ i : Fin n, ind (y i)) μ_n := by
    rw [hmaj_fun]; exact (integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) hind_int).const_mul _
  have hZ_int : Integrable Z μ_n := hmaj_int.mono'
    ((show Z = fun x ↦ max 0 (-empiricalExpectation x g) from funext hZ_eq) ▸ measurable_const.max
      (measurable_empiricalExpectation (measurable_of_finite g)).neg |>.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by rw [hZ_eq]; exact le_max_left _ _)]; exact hZ_le y)
  have hEZ_le : ∫ y, Z y ∂μ_n ≤ 1 := by
    have hle := integral_mono hZ_int hmaj_int hZ_le
    rw [hmaj_fun, integral_const_mul, integral_empiricalExpectation_pi hind_int, hPint] at hle
    simp only [ind, ↓reduceIte, Bool.false_eq_true] at hle; norm_num [q] at hle; exact hle
  have hsub : ({fun _ : Fin n ↦ false} : Set (Fin n → Bool))ᶜ ⊆
      {x : Fin n → Bool | 4 * ∫ y, Z y ∂μ_n + 1 ≤ Z x} := by
    intro x hx; rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    have hex : ∃ i : Fin n, x i = true := by
      by_contra hall; push Not at hall; exact hx (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    have hsum_ge : 1 ≤ ∑ i : Fin n, ind (x i) :=
      (by simp [hi₀, ind] : (1 : ℝ) ≤ ind (x i₀)).trans
        (Finset.single_le_sum (fun i _ ↦ hind_nn (x i)) (Finset.mem_univ i₀))
    change 4 * ∫ y, Z y ∂μ_n + 1 ≤ Z x; rw [hZ_eq, hneg_emp]
    exact (by linarith : 4 * ∫ y, Z y ∂μ_n + 1 ≤ _).trans (le_max_right _ _)
  have hsingle : μ_n.real ({fun _ : Fin n ↦ false} : Set (Fin n → Bool)) = (1 - q) ^ n := by
    have hpi : ({fun _ : Fin n ↦ false} : Set (Fin n → Bool)) =
        Set.univ.pi (fun _ : Fin n ↦ ({false} : Set Bool)) := by ext x; simp [funext_iff]
    have hPf : P {false} = ENNReal.ofReal (1 - q) := by
      dsimp only [P]; rw [add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton false),
        Measure.dirac_apply' _ (measurableSet_singleton false)]
      simp [smul_eq_mul]
    rw [Measure.real, hpi, Measure.pi_pi]; simp_rw [hPf]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hq1]
  have hpow_le : (1 - q) ^ n ≤ 10 / 11 := by
    calc (1 - q) ^ n ≤ Real.exp (-q) ^ n :=
          pow_le_pow_left₀ hq1 (by linarith [Real.add_one_le_exp (-q)]) n
      _ = (Real.exp (1 / 10 : ℝ))⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num [n, q]
      _ ≤ 10 / 11 := by
          rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
  have hlhs : 1 / 11 ≤ μ_n.real {x | 4 * ∫ y, Z y ∂μ_n + 1 ≤ Z x} := by
    have hc := measureReal_compl (measurableSet_singleton (fun _ : Fin n ↦ false)) (μ := μ_n)
    rw [probReal_univ, hsingle] at hc
    exact ((by norm_num : (1 / 11 : ℝ) ≤ 1 - 10 / 11).trans (sub_le_sub_left hpow_le 1)).trans
      (hc.symm.le.trans (measureReal_mono hsub))
  have hrhs : (1 : ℝ) * Real.Gamma (1 / 2) *
      (√(32 / (Fintype.card (Fin n) : ℝ)) * 2 / 1) ^ (1 : ℝ) < 2 / 25 := by
    rw [one_mul, Real.Gamma_one_half_eq, div_one, Real.rpow_one, Fintype.card_fin]
    have hs : √(32 / (n : ℝ)) < 1 / 50 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [n]
    have hpi : √Real.pi < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact Real.pi_lt_four
    exact (mul_lt_mul_of_pos_right hpi (mul_pos (Real.sqrt_pos.mpr (by norm_num [n]))
      zero_lt_two)).trans (by linarith)
  dsimp only [Z, μ_n, ℱ] at hlhs; linarith

end CaseOneRefutations

end Papers.arxiv_2211_17155

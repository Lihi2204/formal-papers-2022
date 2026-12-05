module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Tallman, Mike West, "On Entropic
   Tilting and Predictive Conditioning", arXiv:2207.10013 (v1),
   https://arxiv.org/abs/2207.10013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Papers.arxiv_2207_10013.Defs
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Exponential Family Geometry of Entropic Tilting

This module formalizes Section 3.1–3.3 of Tallman and West, *On Entropic Tilting and Predictive
Conditioning* (`arXiv:2207.10013v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers.

## Main declarations

- `IsMinimalScore`, `scoreTiltedMeasure_injOn_of_isMinimalScore`: parameter identifiability of the
  exponentially tilted family (`ET.tex` §3.1).
- `convex_tiltedIntegrableExpSet`, `convexOn_scoreCumulant`,
  `strictConvexOn_scoreCumulant_of_isMinimalScore`: domain convexity and cumulant convexity via
  Hölder's inequality (`ET.tex` §3.2).
- `exists_dominated_norm_pow_mul_exp_of_mem_interior`,
  `integrable_norm_pow_mul_exp_of_mem_interior`, `memLp_score_scoreTiltedMeasure`,
  `hasFDerivAt_scoreCumulant`, `hasDerivAt_scoreCumulant_coord`, `monotoneOn_scoreMean_coord`,
  `scoreCovMatrix`, `hasFDerivAt_scoreMean`, `posSemidef_scoreCovMatrix`,
  `posDef_scoreCovMatrix_iff_isMinimalScore`: moment existence, Fréchet derivatives of $c(\tau)$
  and $E_{f_\tau}[s(y)]$, coordinate monotonicity, and covariance positive definiteness
  (`ET.tex` §3.3).

## Source correspondence

- `ET.tex` §3.1–§3.3 (lines 279–322).

## Formalization notes

- Section 3.3 (`ET.tex:321`) states without qualification that the score covariance matrix is
  positive definite for all $\tau$; `posDef_scoreCovMatrix_iff_isMinimalScore` proves that
  positive definiteness holds if and only if the score vector satisfies `IsMinimalScore`
  (no nonzero linear combination $\langle v, s(y) \rangle$ is $p$-almost surely constant).
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2207_10013

section MinimalityAndUniqueness

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- Minimality (non-degeneracy) of the score vector $s(y)$ under baseline $p$: no nonzero
direction $v \in \mathbb{R}^\iota$ has $\langle v, s(y) \rangle$ almost surely constant. -/
def IsMinimalScore (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ v : EuclideanSpace ℝ ι, v ≠ 0 → ¬ ∃ c : ℝ, (fun y ↦ ⟪v, score y⟫_ℝ) =ᵐ[p] fun _ ↦ c

/-- Definitional characterization of `IsMinimalScore`. -/
theorem isMinimalScore_def (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι) :
    IsMinimalScore p score ↔
      ∀ v : EuclideanSpace ℝ ι, v ≠ 0 → ¬ ∃ c : ℝ, (fun y ↦ ⟪v, score y⟫_ℝ) =ᵐ[p] fun _ ↦ c :=
  Iff.rfl

/-- Parameter identifiability of the tilted family under `IsMinimalScore`: distinct natural
parameters $\tau_1 \ne \tau_2$ yield distinct tilted measures $f_{\tau_1} \ne f_{\tau_2}$. -/
theorem scoreTiltedMeasure_injOn_of_isMinimalScore {p : Measure Ω} [SigmaFinite p]
    {score : Ω → EuclideanSpace ℝ ι} (hmin : IsMinimalScore p score) :
    Set.InjOn (scoreTiltedMeasure p score) (tiltedIntegrableExpSet p score) := by
  intro τ₁ hτ₁ τ₂ hτ₂ heq
  rcases eq_or_ne p 0 with rfl | hp
  · by_contra hne
    exact hmin (τ₁ - τ₂) (sub_ne_zero.mpr hne) ⟨0, by simp [EventuallyEq]⟩
  have : NeZero p := ⟨hp⟩
  by_contra hne
  have hrn : (scoreTiltedMeasure p score τ₁).rnDeriv p =ᵐ[p]
      (scoreTiltedMeasure p score τ₂).rnDeriv p := by rw [heq]
  refine hmin (τ₁ - τ₂) (sub_ne_zero.mpr hne)
    ⟨scoreCumulant p score τ₁ - scoreCumulant p score τ₂, ?_⟩
  filter_upwards [rnDeriv_scoreTiltedMeasure hτ₁, rnDeriv_scoreTiltedMeasure hτ₂, hrn]
    with y hy₁ hy₂ hy
  rw [hy₁, hy₂, ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le,
    Real.exp_eq_exp] at hy
  rw [inner_sub_left]
  linarith

end MinimalityAndUniqueness

section Convexity

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- Natural parameter domain `tiltedIntegrableExpSet p score` is convex over `ℝ`. -/
theorem convex_tiltedIntegrableExpSet (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι) :
    Convex ℝ (tiltedIntegrableExpSet p score) := by
  intro τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab
  rw [mem_tiltedIntegrableExpSet_iff] at hτ₁ hτ₂ ⊢
  have hae : AEMeasurable (fun y ↦ Real.exp ⟪a • τ₁ + b • τ₂, score y⟫_ℝ) p := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp only [zero_smul, zero_add]
      obtain rfl : b = 1 := by linarith
      simpa using hτ₂.1.aemeasurable
    · rcases eq_or_ne b 0 with rfl | hb0
      · simp only [zero_smul, add_zero]
        obtain rfl : a = 1 := by linarith
        simpa using hτ₁.1.aemeasurable
      · have h1 : AEMeasurable (fun y ↦ ⟪τ₁, score y⟫_ℝ) p := by
          simpa [Real.log_exp] using hτ₁.1.aemeasurable.log
        have h2 : AEMeasurable (fun y ↦ ⟪τ₂, score y⟫_ℝ) p := by
          simpa [Real.log_exp] using hτ₂.1.aemeasurable.log
        have hlin : (fun y ↦ Real.exp ⟪a • τ₁ + b • τ₂, score y⟫_ℝ) =
            fun y ↦ Real.exp (a * ⟪τ₁, score y⟫_ℝ + b * ⟪τ₂, score y⟫_ℝ) := by
          ext y; rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
        rw [hlin]
        exact ((h1.const_mul a).add (h2.const_mul b)).exp
  refine ((hτ₁.const_mul a).add (hτ₂.const_mul b)).mono' hae.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, inner_add_left, inner_smul_left, inner_smul_left]
  simpa only [Pi.add_apply, conj_trivial, smul_eq_mul] using
    convexOn_exp.2 (mem_univ ⟪τ₁, score y⟫_ℝ) (mem_univ ⟪τ₂, score y⟫_ℝ) ha hb hab

/-- Convexity of the cumulant generating function $c(\tau)$ on `tiltedIntegrableExpSet p score`
via Hölder's inequality (`ET.tex` §3.2). -/
theorem convexOn_scoreCumulant (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι) :
    ConvexOn ℝ (tiltedIntegrableExpSet p score) (scoreCumulant p score) := by
  refine ⟨convex_tiltedIntegrableExpSet p score, fun τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp
  · simp [scoreCumulant_def]
  have : NeZero p := ⟨hp⟩
  have hτab : a • τ₁ + b • τ₂ ∈ tiltedIntegrableExpSet p score :=
    convex_tiltedIntegrableExpSet p score hτ₁ hτ₂ ha hb hab
  have h1 : Integrable (fun y ↦ Real.exp ⟪τ₁, score y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p score τ₁).1 hτ₁
  have h2 : Integrable (fun y ↦ Real.exp ⟪τ₂, score y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p score τ₂).1 hτ₂
  have hab_int : Integrable (fun y ↦ Real.exp ⟪a • τ₁ + b • τ₂, score y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p score _).1 hτab
  have hholder := ENNReal.lintegral_mul_norm_pow_le
    (f := fun y ↦ ENNReal.ofReal (Real.exp ⟪τ₁, score y⟫_ℝ))
    (g := fun y ↦ ENNReal.ofReal (Real.exp ⟪τ₂, score y⟫_ℝ))
    (ENNReal.measurable_ofReal.comp_aemeasurable h1.1.aemeasurable)
    (ENNReal.measurable_ofReal.comp_aemeasurable h2.1.aemeasurable) ha hb hab
  have hpt : (fun y ↦ ENNReal.ofReal (Real.exp ⟪τ₁, score y⟫_ℝ) ^ a *
      ENNReal.ofReal (Real.exp ⟪τ₂, score y⟫_ℝ) ^ b) =
      fun y ↦ ENNReal.ofReal (Real.exp ⟪a • τ₁ + b • τ₂, score y⟫_ℝ) := by
    ext y
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, inner_add_left,
      inner_smul_left, inner_smul_left]
    congr 2; simp only [conj_trivial]; ring
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hab_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← exp_scoreCumulant hτab, ← exp_scoreCumulant hτ₁, ← exp_scoreCumulant hτ₂,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    Real.exp_le_exp] at hholder
  simpa [smul_eq_mul, mul_comm] using hholder

/-- Strict convexity of $c(\tau)$ on `tiltedIntegrableExpSet p score` when `IsMinimalScore`
holds, proved via the equality characterization of Hölder's inequality. -/
theorem strictConvexOn_scoreCumulant_of_isMinimalScore {p : Measure Ω} [SigmaFinite p]
    {score : Ω → EuclideanSpace ℝ ι} (hmin : IsMinimalScore p score) :
    StrictConvexOn ℝ (tiltedIntegrableExpSet p score) (scoreCumulant p score) := by
  refine ⟨convex_tiltedIntegrableExpSet p score, fun τ₁ hτ₁ τ₂ hτ₂ hne a b ha hb hab ↦ ?_⟩
  have hle := (convexOn_scoreCumulant p score).2 hτ₁ hτ₂ ha.le hb.le hab
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rcases eq_or_ne p 0 with rfl | hp
  · exact hmin (τ₁ - τ₂) (sub_ne_zero.mpr hne) ⟨0, by simp [EventuallyEq]⟩
  have : NeZero p := ⟨hp⟩
  have hτab : a • τ₁ + b • τ₂ ∈ tiltedIntegrableExpSet p score :=
    convex_tiltedIntegrableExpSet p score hτ₁ hτ₂ ha.le hb.le hab
  have h1 : Integrable (fun y ↦ Real.exp ⟪τ₁, score y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p score τ₁).1 hτ₁
  have h2 : Integrable (fun y ↦ Real.exp ⟪τ₂, score y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p score τ₂).1 hτ₂
  have hab_int : Integrable (fun y ↦ Real.exp ⟪a • τ₁ + b • τ₂, score y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p score _).1 hτab
  have ha1 : a < 1 := by linarith
  have hp_conj : (1 / a).HolderConjugate (1 / b) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, by simp [hab]⟩
    rw [one_div, one_lt_inv₀ ha]; exact ha1
  let F : Ω → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (a * ⟪τ₁, score y⟫_ℝ))
  let G : Ω → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (b * ⟪τ₂, score y⟫_ℝ))
  have hFp : (fun y ↦ F y ^ (1 / a)) = fun y ↦ ENNReal.ofReal (Real.exp ⟪τ₁, score y⟫_ℝ) := by
    ext y; dsimp [F]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
    congr 2; field_simp [ha.ne']
  have hGq : (fun y ↦ G y ^ (1 / b)) = fun y ↦ ENNReal.ofReal (Real.exp ⟪τ₂, score y⟫_ℝ) := by
    ext y; dsimp [G]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
    congr 2; field_simp [hb.ne']
  have hFG : F * G = fun y ↦ ENNReal.ofReal (Real.exp ⟪a • τ₁ + b • τ₂, score y⟫_ℝ) := by
    ext y; simp only [Pi.mul_apply, F, G, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      inner_add_left, inner_smul_left, conj_trivial]
  have hF_lint : ∫⁻ y, F y ^ (1 / a) ∂p = ENNReal.ofReal (Real.exp (scoreCumulant p score τ₁)) := by
    rw [hFp, ← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      exp_scoreCumulant hτ₁]
  have hG_lint : ∫⁻ y, G y ^ (1 / b) ∂p = ENNReal.ofReal (Real.exp (scoreCumulant p score τ₂)) := by
    rw [hGq, ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      exp_scoreCumulant hτ₂]
  have hFG_lint : ∫⁻ y, (F * G) y ∂p =
      (∫⁻ y, F y ^ (1 / a) ∂p) ^ (1 / (1 / a)) * (∫⁻ y, G y ^ (1 / b) ∂p) ^ (1 / (1 / b)) := by
    rw [hFG,
      ← ofReal_integral_eq_lintegral_ofReal hab_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← exp_scoreCumulant hτab, hF_lint, hG_lint, one_div_one_div, one_div_one_div,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 2; simp only [smul_eq_mul] at heq; linarith
  have hF_meas : AEMeasurable F p := by
    have : AEMeasurable (fun y ↦ Real.exp (a * ⟪τ₁, score y⟫_ℝ)) p := by
      simpa [Real.log_exp] using (h1.1.aemeasurable.log.const_mul a).exp
    exact ENNReal.measurable_ofReal.comp_aemeasurable this
  have hG_meas : AEMeasurable G p := by
    have : AEMeasurable (fun y ↦ Real.exp (b * ⟪τ₂, score y⟫_ℝ)) p := by
      simpa [Real.log_exp] using (h2.1.aemeasurable.log.const_mul b).exp
    exact ENNReal.measurable_ofReal.comp_aemeasurable this
  have hiff := (ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top (f := F) (g := G)
    hp_conj hF_meas hG_meas (hF_lint ▸ ENNReal.ofReal_ne_top) (hG_lint ▸ ENNReal.ofReal_ne_top)
    (hF_lint ▸ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    (hG_lint ▸ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')).1 hFG_lint
  refine hmin (τ₁ - τ₂) (sub_ne_zero.mpr hne)
    ⟨scoreCumulant p score τ₁ - scoreCumulant p score τ₂, ?_⟩
  filter_upwards [hiff] with y hy
  have hy' : (∫⁻ z, F z ^ (1 / a) ∂p)⁻¹ * (F y ^ (1 / a)) =
      (∫⁻ z, G z ^ (1 / b) ∂p)⁻¹ * (G y ^ (1 / b)) := hy
  rw [congrFun hFp y, congrFun hGq y, hF_lint, hG_lint] at hy'
  have hinv1 : (ENNReal.ofReal (Real.exp (scoreCumulant p score τ₁)))⁻¹ =
      ENNReal.ofReal (Real.exp (-scoreCumulant p score τ₁)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]
  have hinv2 : (ENNReal.ofReal (Real.exp (scoreCumulant p score τ₂)))⁻¹ =
      ENNReal.ofReal (Real.exp (-scoreCumulant p score τ₂)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]
  rw [hinv1, hinv2, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add,
    ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le,
    Real.exp_eq_exp] at hy'
  rw [inner_sub_left]; linarith

end Convexity

section MomentsAndDerivatives

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

private lemma norm_le_sum_abs_euclid (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ ∑ i : ι, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i : ι ↦ |x i|) fun _ _ ↦ abs_nonneg _

private lemma norm_pow_le_factorial_mul_exp {r : ℝ} (hr : 0 < r) (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u ^ k ≤ (Nat.factorial k : ℝ) / r ^ k * Real.exp (r * u) := by
  have hsum : (r * u) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (r * u) :=
    Real.sum_le_exp_of_nonneg (mul_nonneg hr.le hu) (k + 1) |>.trans'
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (mul_nonneg hr.le hu) i)
        (Nat.cast_nonneg (Nat.factorial i))) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hsum
  rw [mul_pow] at hsum
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr k)]
  nlinarith

/-- Measurability of `score` follows automatically when `tiltedIntegrableExpSet p score` has
nonempty interior. -/
theorem aemeasurable_score_of_mem_interior {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι}
    {τ₀ : EuclideanSpace ℝ ι} (hτ₀ : τ₀ ∈ interior (tiltedIntegrableExpSet p score)) :
    AEMeasurable score p := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hτ₀)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hcoord (i : ι) : AEMeasurable (fun y ↦ score y i) p := by
    let η : EuclideanSpace ℝ ι := τ₀ + δ • EuclideanSpace.single i 1
    have hη_mem : η ∈ tiltedIntegrableExpSet p score := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single, norm_one, mul_one, abs_of_pos hδ]
      exact half_lt_self hr
    have hτ₀_int : Integrable (fun y ↦ Real.exp ⟪τ₀, score y⟫_ℝ) p :=
      (mem_tiltedIntegrableExpSet_iff p score τ₀).1 (interior_subset hτ₀)
    have hη_int : Integrable (fun y ↦ Real.exp ⟪η, score y⟫_ℝ) p :=
      (mem_tiltedIntegrableExpSet_iff p score η).1 hη_mem
    have hlog1 : AEMeasurable (fun y ↦ ⟪τ₀, score y⟫_ℝ) p := by
      simpa [Real.log_exp] using hτ₀_int.1.aemeasurable.log
    have hlog2 : AEMeasurable (fun y ↦ ⟪η, score y⟫_ℝ) p := by
      simpa [Real.log_exp] using hη_int.1.aemeasurable.log
    have hdiff : (fun y ↦ score y i) =
        fun y ↦ δ⁻¹ * (⟪η, score y⟫_ℝ - ⟪τ₀, score y⟫_ℝ) := by
      ext y
      simp only [η, inner_add_left, inner_smul_left, conj_trivial,
        EuclideanSpace.inner_single_left, map_one, one_mul]
      field_simp [hδ.ne']
      ring
    rw [hdiff]
    exact (hlog2.sub hlog1).const_mul δ⁻¹
  have hdecomp : score = fun y ↦ ∑ i : ι, score y i • EuclideanSpace.single i (1 : ℝ) := by
    ext y j
    simp [Pi.single_apply]
  rw [hdecomp]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hcoord i).smul_const _

/-- Uniform integrable domination of `‖score y‖ ^ k * exp ⟪τ, score y⟫_ℝ` on a ball around any
interior point $\tau_0$ of `tiltedIntegrableExpSet p score` (`ET.tex` §3.3). -/
theorem exists_dominated_norm_pow_mul_exp_of_mem_interior {p : Measure Ω}
    {score : Ω → EuclideanSpace ℝ ι} {τ₀ : EuclideanSpace ℝ ι}
    (hτ₀ : τ₀ ∈ interior (tiltedIntegrableExpSet p score)) (k : ℕ) :
    ∃ δ > 0, ∃ G : Ω → ℝ, Integrable G p ∧
      ∀ y, ∀ τ ∈ Metric.ball τ₀ δ, ‖score y‖ ^ k * Real.exp ⟪τ, score y⟫_ℝ ≤ G y := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hτ₀)
  let m : ℝ := (Fintype.card ι : ℝ) + 1
  let δ : ℝ := r / (4 * m)
  have hδ : 0 < δ := by positivity
  let step : ℝ := 2 * m * δ
  let corner : ι × Bool → EuclideanSpace ℝ ι := fun ib ↦
    τ₀ + (if ib.2 then step else -step) • EuclideanSpace.single ib.1 1
  have hcorner_mem (ib : ι × Bool) : corner ib ∈ tiltedIntegrableExpSet p score := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      PiLp.norm_single, norm_one, mul_one]
    have hstep_lt : step < r := by
      dsimp only [step, δ]
      rw [show 2 * m * (r / (4 * m)) = r / 2 by field_simp [show m ≠ 0 by positivity]; norm_num]
      exact half_lt_self hr
    split_ifs
    · rwa [abs_of_pos (by positivity)]
    · rwa [abs_neg, abs_of_pos (by positivity)]
  let C : ℝ := (Nat.factorial k : ℝ) / δ ^ k
  let G : Ω → ℝ := fun y ↦
    Real.exp ⟪τ₀, score y⟫_ℝ + C * ∑ ib : ι × Bool, Real.exp ⟪corner ib, score y⟫_ℝ
  refine ⟨δ, hδ, G, ?_, fun y τ hτ ↦ ?_⟩
  · exact ((mem_tiltedIntegrableExpSet_iff p score τ₀).1 (interior_subset hτ₀)).add
      ((integrable_finsetSum Finset.univ fun ib _ ↦
        (mem_tiltedIntegrableExpSet_iff p score (corner ib)).1 (hcorner_mem ib)).const_mul C)
  · have hτ_diff : ⟪τ, score y⟫_ℝ ≤ ⟪τ₀, score y⟫_ℝ + δ * ‖score y‖ := by
      have hsub : ⟪τ, score y⟫_ℝ - ⟪τ₀, score y⟫_ℝ = ⟪τ - τ₀, score y⟫_ℝ := by
        rw [inner_sub_left]
      have habs : ⟪τ - τ₀, score y⟫_ℝ ≤ δ * ‖score y‖ :=
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (Metric.mem_ball.mp hτ).le (norm_nonneg _)))
      linarith
    have hpow : ‖score y‖ ^ k ≤ C * Real.exp (δ * ‖score y‖) :=
      norm_pow_le_factorial_mul_exp hδ k ‖score y‖ (norm_nonneg _)
    rcases isEmpty_or_nonempty ι with hemp | hne
    · have hzero : score y = 0 := Subsingleton.elim _ _
      simp only [hzero, norm_zero, inner_zero_right, Real.exp_zero, mul_one, G,
        Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
      cases k <;> simp
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : ι ↦ |score y i|)
        Finset.univ_nonempty
      have hnorm_le : ‖score y‖ ≤ m * |score y i₀| := by
        have h1 : ‖score y‖ ≤ (Fintype.card ι : ℝ) * |score y i₀| :=
          (norm_le_sum_abs_euclid (score y)).trans
            ((Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)).trans_eq (by simp))
        nlinarith [abs_nonneg (score y i₀)]
      have hexp_bound : Real.exp (⟪τ₀, score y⟫_ℝ + 2 * δ * ‖score y‖) ≤
          ∑ ib : ι × Bool, Real.exp ⟪corner ib, score y⟫_ℝ := by
        rcases le_total 0 (score y i₀) with hpos | hneg
        · refine (Real.exp_le_exp.mpr ?_).trans
            (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le)
              (Finset.mem_univ (i₀, true)))
          simp only [corner, ite_true, inner_add_left, inner_smul_left, conj_trivial,
            EuclideanSpace.inner_single_left, map_one, one_mul, step]
          rw [abs_of_nonneg hpos] at hnorm_le
          nlinarith
        · refine (Real.exp_le_exp.mpr ?_).trans
            (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le)
              (Finset.mem_univ (i₀, false)))
          simp only [corner, Bool.false_eq_true, ↓reduceIte, inner_add_left, inner_smul_left,
            conj_trivial, EuclideanSpace.inner_single_left, map_one, one_mul, step]
          rw [abs_of_nonpos hneg] at hnorm_le
          nlinarith
      calc ‖score y‖ ^ k * Real.exp ⟪τ, score y⟫_ℝ
        _ ≤ (C * Real.exp (δ * ‖score y‖)) * Real.exp (⟪τ₀, score y⟫_ℝ + δ * ‖score y‖) :=
            mul_le_mul hpow (Real.exp_le_exp.mpr hτ_diff) (Real.exp_pos _).le (by positivity)
        _ = C * Real.exp (⟪τ₀, score y⟫_ℝ + 2 * δ * ‖score y‖) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C * ∑ ib : ι × Bool, Real.exp ⟪corner ib, score y⟫_ℝ :=
            mul_le_mul_of_nonneg_left hexp_bound (by positivity)
        _ ≤ G y := le_add_of_nonneg_left (Real.exp_pos _).le

/-- Polynomial-exponential moments `‖score y‖ ^ k * exp ⟪τ, score y⟫_ℝ` are $p$-integrable at
every interior point $\tau$ of `tiltedIntegrableExpSet p score` (`ET.tex` §3.3). -/
theorem integrable_norm_pow_mul_exp_of_mem_interior {p : Measure Ω}
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) (k : ℕ) :
    Integrable (fun y ↦ ‖score y‖ ^ k * Real.exp ⟪τ, score y⟫_ℝ) p := by
  obtain ⟨δ, hδ, G, hG, hbound⟩ := exists_dominated_norm_pow_mul_exp_of_mem_interior hτ k
  have hmeas := aemeasurable_score_of_mem_interior hτ
  refine hG.mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact (hmeas.norm.pow_const k).mul
      (((innerSL ℝ τ).continuous.measurable.comp_aemeasurable hmeas).exp) |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) k) (Real.exp_pos _).le)]
    exact hbound y τ (Metric.mem_ball_self hδ)

/-- Under `scoreTiltedMeasure p score τ` for $\tau$ in the interior domain, `score` belongs to
$L^q$ for every finite $q \in \mathbb{R}_{\ge 0}$ (`ET.tex` §3.3). -/
theorem memLp_score_scoreTiltedMeasure {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι}
    {τ : EuclideanSpace ℝ ι} (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) (q : ℝ≥0) :
    MemLp score q (scoreTiltedMeasure p score τ) := by
  have hmeas : AEStronglyMeasurable score (scoreTiltedMeasure p score τ) :=
    (aemeasurable_score_of_mem_interior hτ).aestronglyMeasurable.mono_ac
      (scoreTiltedMeasure_ac_and_symm (interior_subset hτ)).1
  by_cases hq : q = 0
  · subst hq
    exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.coe_ne_zero.mpr hq) ENNReal.coe_ne_top hmeas]
  simp only [← ofReal_norm, ENNReal.coe_toReal,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (NNReal.coe_nonneg q)]
  refine Integrable.lintegral_lt_top ?_
  rw [scoreTiltedMeasure_def,
    integrable_tilted_iff ((mem_tiltedIntegrableExpSet_iff p score τ).1 (interior_subset hτ))]
  obtain ⟨k, hk⟩ := exists_nat_ge (q : ℝ)
  have hdom := (integrable_norm_pow_mul_exp_of_mem_interior hτ 0).add
    (integrable_norm_pow_mul_exp_of_mem_interior hτ k)
  refine hdom.mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · have hms := aemeasurable_score_of_mem_interior hτ
    exact (((innerSL ℝ τ).continuous.measurable.comp_aemeasurable hms).exp.mul
      (hms.norm.pow_const (q : ℝ))).aestronglyMeasurable
  · simp only [Pi.add_apply, pow_zero, one_mul, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_exp,
      abs_rpow_of_nonneg (norm_nonneg _), abs_norm]
    rcases le_total ‖score y‖ 1 with h1 | h1
    · have hrp : ‖score y‖ ^ (q : ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg _) h1 q.2
      nlinarith [Real.exp_pos ⟪τ, score y⟫_ℝ, pow_nonneg (norm_nonneg (score y)) k]
    · have hrp : ‖score y‖ ^ (q : ℝ) ≤ ‖score y‖ ^ k :=
        (Real.rpow_le_rpow_of_exponent_le h1 hk).trans_eq (Real.rpow_natCast _ k)
      nlinarith [Real.exp_pos ⟪τ, score y⟫_ℝ]

private lemma norm_innerSL_le (x : EuclideanSpace ℝ ι) : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ by
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm x v

/-- Fréchet differentiability of the unnormalized moment generating integral
$\tau \mapsto \int \exp\langle \tau, s(y) \rangle \, dp(y)$ on
`interior (tiltedIntegrableExpSet)`. -/
theorem hasFDerivAt_integral_exp_inner {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι}
    {τ₀ : EuclideanSpace ℝ ι} (hτ₀ : τ₀ ∈ interior (tiltedIntegrableExpSet p score)) :
    HasFDerivAt (fun τ ↦ ∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p)
      (∫ y, Real.exp ⟪τ₀, score y⟫_ℝ • innerSL ℝ (score y) ∂p) τ₀ := by
  obtain ⟨δ, hδ, G, hG, hbound⟩ := exists_dominated_norm_pow_mul_exp_of_mem_interior hτ₀ 1
  have hmeas := aemeasurable_score_of_mem_interior hτ₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun τ y ↦ Real.exp ⟪τ, score y⟫_ℝ)
    (F' := fun τ y ↦ Real.exp ⟪τ, score y⟫_ℝ • innerSL ℝ (score y))
    (Metric.ball_mem_nhds τ₀ hδ) ?_
    ((mem_tiltedIntegrableExpSet_iff p score τ₀).1 (interior_subset hτ₀)) ?_ ?_ hG ?_
  · filter_upwards [isOpen_interior.mem_nhds hτ₀] with τ hτ
    exact ((mem_tiltedIntegrableExpSet_iff p score τ).1 (interior_subset hτ)).1
  · exact (((innerSL ℝ τ₀).continuous.measurable.comp_aemeasurable hmeas).exp.smul
      ((innerSL ℝ (E := EuclideanSpace ℝ ι)).continuous.measurable.comp_aemeasurable
        hmeas)).aestronglyMeasurable
  · refine ae_of_all _ fun y τ hτ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp ⟪τ, score y⟫_ℝ * ‖innerSL ℝ (score y)‖
      _ ≤ Real.exp ⟪τ, score y⟫_ℝ * ‖score y‖ :=
          mul_le_mul_of_nonneg_left (norm_innerSL_le _) (Real.exp_pos _).le
      _ = ‖score y‖ ^ 1 * Real.exp ⟪τ, score y⟫_ℝ := by ring
      _ ≤ G y := hbound y τ hτ
  · refine ae_of_all _ fun y τ _ ↦ ?_
    have hd := HasDerivAt.comp_hasFDerivAt τ (Real.hasDerivAt_exp ⟪score y, τ⟫_ℝ)
      (innerSL ℝ (score y)).hasFDerivAt
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (score y)] using hd

private lemma integrable_exp_inner_smul_score {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι}
    {τ : EuclideanSpace ℝ ι} (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) :
    Integrable (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ • score y) p := by
  have hmeas := aemeasurable_score_of_mem_interior hτ
  refine (integrable_norm_pow_mul_exp_of_mem_interior hτ 1).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact (((innerSL ℝ τ).continuous.measurable.comp_aemeasurable hmeas).exp.smul
      hmeas).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one, mul_comm]

/-- First derivative of the cumulant generating function (`eq:Esytau`, `ET.tex` §3.3):
$\nabla_\tau c(\tau) = E_{f_\tau}[s(y)]$. -/
theorem hasFDerivAt_scoreCumulant {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι}
    {τ₀ : EuclideanSpace ℝ ι} (hτ₀ : τ₀ ∈ interior (tiltedIntegrableExpSet p score)) :
    HasFDerivAt (scoreCumulant p score) (innerSL ℝ (scoreMean p score τ₀)) τ₀ := by
  rcases eq_or_ne p 0 with rfl | hp
  · have h0 : scoreCumulant (0 : Measure Ω) score = fun _ ↦ 0 := by
      ext τ; simp [scoreCumulant_def]
    have hm0 : scoreMean (0 : Measure Ω) score τ₀ = 0 := by
      simp [scoreMean_def, scoreTiltedMeasure_def]
    rw [h0, hm0, map_zero]
    exact hasFDerivAt_const (0 : ℝ) τ₀
  have : NeZero p := ⟨hp⟩
  have hτ₀_mem := interior_subset (s := tiltedIntegrableExpSet p score) hτ₀
  have hZ : 0 < ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ ∂p :=
    integral_exp_pos ((mem_tiltedIntegrableExpSet_iff p score τ₀).1 hτ₀_mem)
  have hlog : HasFDerivAt (fun τ ↦ Real.log (∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p))
      ((∫ y, Real.exp ⟪τ₀, score y⟫_ℝ ∂p)⁻¹ •
        ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ • innerSL ℝ (score y) ∂p) τ₀ :=
    (hasFDerivAt_integral_exp_inner hτ₀).log hZ.ne'
  have hcum_eq : scoreCumulant p score = fun τ ↦ Real.log (∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p) := by
    ext τ; exact scoreCumulant_def p score τ
  rw [hcum_eq]
  convert hlog using 1
  ext v
  have hmeas := aemeasurable_score_of_mem_interior hτ₀
  have hint_clm : Integrable (fun y ↦ Real.exp ⟪τ₀, score y⟫_ℝ • innerSL ℝ (score y)) p := by
    refine (integrable_norm_pow_mul_exp_of_mem_interior hτ₀ 1).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact (((innerSL ℝ τ₀).continuous.measurable.comp_aemeasurable hmeas).exp.smul
        ((innerSL ℝ (E := EuclideanSpace ℝ ι)).continuous.measurable.comp_aemeasurable
          hmeas)).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_innerSL_le _) (Real.exp_pos _).le
  rw [smul_apply, ContinuousLinearMap.integral_apply hint_clm v,
    innerSL_apply_apply, scoreMean_def, scoreTiltedMeasure_def, integral_tilted]
  have hdiv : ∫ y, (Real.exp ⟪τ₀, score y⟫_ℝ / ∫ z, Real.exp ⟪τ₀, score z⟫_ℝ ∂p) • score y ∂p =
      (∫ z, Real.exp ⟪τ₀, score z⟫_ℝ ∂p)⁻¹ • ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ • score y ∂p := by
    rw [← integral_smul]
    congr 1 with y
    rw [div_eq_inv_mul, mul_smul]
  rw [hdiv, inner_smul_left, conj_trivial]
  congr 1
  have hcomm := (innerSL ℝ v).integral_comp_comm (integrable_exp_inner_smul_score hτ₀)
  simp only [innerSL_apply_apply] at hcomm
  rw [real_inner_comm v (∫ y, Real.exp ⟪τ₀, score y⟫_ℝ • score y ∂p), ← hcomm]
  congr 1 with y
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_right,
    real_inner_comm v (score y)]

/-- Coordinate directional derivative of $c(\tau)$ (`ET.tex` §3.3):
$\frac{\partial c}{\partial \tau_i}(\tau) = E_{f_\tau}[s_i(y)]$. -/
theorem hasDerivAt_scoreCumulant_coord [DecidableEq ι] {p : Measure Ω}
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ scoreCumulant p score (τ + t • EuclideanSpace.single i 1))
      (scoreMean p score τ i) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ τ + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add τ
  have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (by simpa using hasFDerivAt_scoreCumulant hτ) hline
  simpa [Function.comp_def, innerSL_apply_apply, EuclideanSpace.inner_single_right] using hcomp

/-- Coordinate monotonicity (`ET.tex` §3.3): for fixed $\tau$ and coordinate $i$,
$t \mapsto E_{f_{\tau + t e_i}}[s_i(y)]$ is monotone on the open interval of perturbations. -/
theorem monotoneOn_scoreMean_coord [DecidableEq ι] {p : Measure Ω}
    {score : Ω → EuclideanSpace ℝ ι} (τ : EuclideanSpace ℝ ι) (i : ι) :
    MonotoneOn (fun t : ℝ ↦ scoreMean p score (τ + t • EuclideanSpace.single i 1) i)
      {t : ℝ | τ + t • EuclideanSpace.single i 1 ∈ interior (tiltedIntegrableExpSet p score)} := by
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  let ℓ : ℝ → EuclideanSpace ℝ ι := fun t ↦ τ + t • e
  let S : Set ℝ := ℓ ⁻¹' interior (tiltedIntegrableExpSet p score)
  have hconv : ConvexOn ℝ S (fun t : ℝ ↦ scoreCumulant p score (ℓ t)) := by
    refine ⟨?_, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    · intro t₁ ht₁ t₂ ht₂ a b ha hb hab
      change τ + (a * t₁ + b * t₂) • e ∈ interior (tiltedIntegrableExpSet p score)
      have hcomb : τ + (a * t₁ + b * t₂) • e = a • ℓ t₁ + b • ℓ t₂ := by
        have hτ : a • τ + b • τ = τ := by rw [← add_smul, hab, one_smul]
        rw [← hτ]
        dsimp only [ℓ]
        module
      rw [hcomb]
      exact (convex_tiltedIntegrableExpSet p score).interior ht₁ ht₂ ha hb hab
    · dsimp only [ℓ]
      have hcomb : τ + (a • t₁ + b • t₂) • e = a • ℓ t₁ + b • ℓ t₂ := by
        have hτ : a • τ + b • τ = τ := by rw [← add_smul, hab, one_smul]
        rw [← hτ]
        dsimp only [ℓ]
        module
      rw [hcomb]
      exact (convexOn_scoreCumulant p score).2 (interior_subset ht₁) (interior_subset ht₂)
        ha hb hab
  have hderiv : ∀ t ∈ S, HasDerivAt (fun s : ℝ ↦ scoreCumulant p score (ℓ s))
      (scoreMean p score (ℓ t) i) t := fun t ht ↦ by
    have hline : HasDerivAt ℓ e t := by
      simpa [ℓ] using ((hasDerivAt_id t).smul_const e).const_add τ
    have hcomp := HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_scoreCumulant ht) hline
    simpa [Function.comp_def, innerSL_apply_apply, e, EuclideanSpace.inner_single_right] using hcomp
  have hmono := hconv.monotoneOn_deriv fun t ht ↦ (hderiv t ht).differentiableAt
  intro t₁ ht₁ t₂ ht₂ hle
  have h := hmono ht₁ ht₂ hle
  rwa [(hderiv t₁ ht₁).deriv, (hderiv t₂ ht₂).deriv] at h

/-- Covariance matrix $V_{f_\tau}(s(y))$ of the score vector under the tilted measure $f_\tau$
(`eq:Vsytau`, `ET.tex` §3.3). -/
@[expose] noncomputable def scoreCovMatrix (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  TauCeti.covMatrix ((scoreTiltedMeasure p score τ).map score)

/-- Definitional expansion of `scoreCovMatrix`. -/
theorem scoreCovMatrix_def (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) :
    scoreCovMatrix p score τ = TauCeti.covMatrix ((scoreTiltedMeasure p score τ).map score) :=
  rfl

/-- Entrywise covariance formula for `scoreCovMatrix` when $\tau$ lies in the interior domain. -/
@[simp]
theorem scoreCovMatrix_apply {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι}
    {τ : EuclideanSpace ℝ ι} (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) (i j : ι) :
    scoreCovMatrix p score τ i j =
      cov[fun y ↦ score y i, fun y ↦ score y j; scoreTiltedMeasure p score τ] := by
  have hmeas : AEMeasurable score (scoreTiltedMeasure p score τ) :=
    (aemeasurable_score_of_mem_interior hτ).mono_ac
      (scoreTiltedMeasure_ac_and_symm (interior_subset hτ)).1
  rw [scoreCovMatrix_def, TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) hmeas]
  rfl

/-- The score covariance matrix `scoreCovMatrix p score τ` is positive semidefinite for every
interior tilting parameter $\tau$ (`ET.tex` §3.3). -/
theorem posSemidef_scoreCovMatrix {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι}
    {τ : EuclideanSpace ℝ ι} (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) :
    (scoreCovMatrix p score τ).PosSemidef := by
  rcases eq_or_ne p 0 with rfl | hp
  · have h0 : scoreCovMatrix (0 : Measure Ω) score τ = 0 := by
      ext i j; simp [scoreCovMatrix_def, TauCeti.covMatrix_apply, scoreTiltedMeasure_def]
    rw [h0]
    exact Matrix.PosSemidef.zero
  have : NeZero p := ⟨hp⟩
  have : IsProbabilityMeasure (scoreTiltedMeasure p score τ) :=
    isProbabilityMeasure_scoreTiltedMeasure (interior_subset hτ)
  have hmeas : AEMeasurable score (scoreTiltedMeasure p score τ) :=
    (aemeasurable_score_of_mem_interior hτ).mono_ac
      (scoreTiltedMeasure_ac_and_symm (interior_subset hτ)).1
  have hlp : MemLp id 2 ((scoreTiltedMeasure p score τ).map score) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas).2 (memLp_score_scoreTiltedMeasure hτ 2)
  exact TauCeti.posSemidef_covMatrix _ hlp

/-- Sharp characterization of positive definiteness (`ET.tex` §3.3 erratum): for any interior
$\tau$, `scoreCovMatrix p score τ` is positive definite if and only if `IsMinimalScore p score`. -/
theorem posDef_scoreCovMatrix_iff_isMinimalScore {p : Measure Ω} [IsFiniteMeasure p]
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) :
    (scoreCovMatrix p score τ).PosDef ↔ IsMinimalScore p score := by
  rcases eq_or_ne p 0 with rfl | hp
  · have h0 : scoreCovMatrix (0 : Measure Ω) score τ = 0 := by
      ext i j; simp [scoreCovMatrix_def, TauCeti.covMatrix_apply, scoreTiltedMeasure_def]
    rw [h0]
    constructor
    · intro hpos v hv
      have hlt :=
        hpos.dotProduct_mulVec_pos (x := v.ofLp) (fun h0 ↦ hv (WithLp.ofLp_injective 2 h0))
      simp at hlt
    · intro hmin
      have hemp : IsEmpty ι := ⟨fun i ↦ by
        classical
        exact hmin (EuclideanSpace.single i 1) (by simp) ⟨0, by simp [EventuallyEq]⟩⟩
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_zero, fun x hx ↦ ?_⟩
      exact False.elim (hx (funext fun i ↦ hemp.elim i))
  have : NeZero p := ⟨hp⟩
  let fτ := scoreTiltedMeasure p score τ
  have hprob : IsProbabilityMeasure fτ :=
    isProbabilityMeasure_scoreTiltedMeasure (interior_subset hτ)
  have hlp : MemLp score 2 fτ := memLp_score_scoreTiltedMeasure hτ 2
  have hcoord_lp (i : ι) : MemLp (fun y ↦ score y i) 2 fτ := by
    simpa only [EuclideanSpace.coe_proj] using
      hlp.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hquad (v : ι → ℝ) :
      dotProduct v (Matrix.mulVec (scoreCovMatrix p score τ) v) =
        Var[fun y ↦ ⟪WithLp.toLp 2 v, score y⟫_ℝ; fτ] := by
    have hinner : (fun y ↦ ⟪WithLp.toLp 2 v, score y⟫_ℝ) = fun y ↦ ∑ i, v i * score y i := by
      ext y; simp [PiLp.inner_apply, mul_comm]
    rw [hinner, ProbabilityTheory.variance_fun_sum fun i ↦ (hcoord_lp i).const_mul (v i)]
    simp only [dotProduct, Matrix.mulVec, scoreCovMatrix_apply hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v hv ↦ ?_, fun hmin ↦ ⟨TauCeti.isHermitian_covMatrix _, fun x hx ↦ ?_⟩⟩
  · rintro ⟨c, hc⟩
    have hc_tilted : (fun y ↦ ⟪v, score y⟫_ℝ) =ᵐ[fτ] fun _ ↦ c :=
      (scoreTiltedMeasure_ac_and_symm (interior_subset hτ)).1.ae_le hc
    have hm_v : AEMeasurable (fun y ↦ ⟪v, score y⟫_ℝ) fτ :=
      (innerSL ℝ v).continuous.aemeasurable.comp_aemeasurable hlp.aestronglyMeasurable.aemeasurable
    have hvar0 : Var[fun y ↦ ⟪v, score y⟫_ℝ; fτ] = 0 := by
      rw [variance_eq_integral hm_v]
      have hint_eq : fτ[fun y ↦ ⟪v, score y⟫_ℝ] = c := by
        rw [integral_congr_ae hc_tilted, integral_const, probReal_univ, one_smul]
      rw [hint_eq]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hc_tilted] with y hy
      simp [hy]
    have hne_lp : WithLp.ofLp v ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
    have hlt := hpos hne_lp
    simp only [star_trivial] at hlt
    rw [hquad, WithLp.toLp_ofLp, hvar0] at hlt
    exact lt_irrefl 0 hlt
  · set v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    simp only [star_trivial]
    rw [hquad]
    refine lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm fun hvar0 ↦ ?_)
    have hv_lp : MemLp (fun y ↦ ⟪v, score y⟫_ℝ) 2 fτ :=
      (innerSL ℝ v).comp_memLp' hlp
    have hae_tilted := ae_eq_integral_of_variance_eq_zero hv_lp hvar0
    exact hmin v hv ⟨fτ[fun y ↦ ⟪v, score y⟫_ℝ],
      (scoreTiltedMeasure_ac_and_symm (interior_subset hτ)).2.ae_le hae_tilted⟩

end MomentsAndDerivatives

end Papers.arxiv_2207_10013

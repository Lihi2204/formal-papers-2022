module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeria Bignozzi, Luca Merlo, Lea Petrella,
   "Inter-order relations between moments of a Student $t$ distribution, with an application to
   $L_p$-quantiles", arXiv:2209.12855, https://arxiv.org/abs/2209.12855v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2209_12855.AsymmetricLoss
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Affine

/-!
# General $L_p$-Quantile Theory

This module formalizes the general $L_p$-quantile functional and its properties from Section 4 of
Bignozzi, Merlo, and Petrella ("Inter-order relations between moments of a Student $t$
distribution, with an application to $L_p$-quantiles", arXiv:2209.12855) in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2209_12855.measureLpQuantile` and `Papers.arxiv_2209_12855.lpQuantile` —
  the $L_p$-quantile functional $\rho_{p,\tau}(Y)$ for $p \ge 1$ and $\tau \in (0, 1)$, recovering
  `MeasureTheory.Measure.quantile` at `p = 1` and the first-order root for `p ≥ 2`.
* `Papers.arxiv_2209_12855.lpQuantile_eq_iff_foc`,
  `Papers.arxiv_2209_12855.existsUnique_foc_lpQuantile`, and
  `Papers.arxiv_2209_12855.lpQuantile_eq_iff_setIntegral_foc` — uniqueness and first-order
  characterizations of $L_p$-quantiles.
* `Papers.arxiv_2209_12855.isMinOn_expected_asymmetricPowerLoss`,
  `Papers.arxiv_2209_12855.expected_asymmetricPowerLoss_lt_of_ne`,
  `Papers.arxiv_2209_12855.isMinOn_expected_asymmetricPowerLoss_one`, and
  `Papers.arxiv_2209_12855.expected_asymmetricPowerLoss_one_lt_of_ne` — global optimality for
  the expected asymmetric power loss.
* `Papers.arxiv_2209_12855.lpQuantile_one_half` and
  `Papers.arxiv_2209_12855.lpQuantile_two_half` — specialization at $\tau = 1/2$ to the
  median ($p = 1$) and the mean ($p = 2$).
* `Papers.arxiv_2209_12855.lpQuantile_affine`, `Papers.arxiv_2209_12855.monotoneOn_lpQuantile`,
  `Papers.arxiv_2209_12855.strictMonoOn_lpQuantile`, and
  `Papers.arxiv_2209_12855.lpQuantile_neg` — law invariance, positive affine equivariance,
  monotonicity in $\tau$, and reflection symmetry.

## Source correspondence

* Section 4: `measureLpQuantile`, `lpQuantile`, first-order
  characterizations (`\eqref{eq:Lpquantile}`), score minimization (`\eqref{eq:Lpquantilescore}`),
  median/mean bridges, positive affine equivariance, monotonicity, and symmetry.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2209_12855

private lemma posPart_mul_of_nonneg {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : (b * x)⁺ = b * x⁺ := by
  rcases le_or_gt 0 x with hx | hx
  · rw [posPart_eq_self.mpr (mul_nonneg hb hx), posPart_eq_self.mpr hx]
  · rw [posPart_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hb hx.le),
      posPart_eq_zero.mpr hx.le, mul_zero]

private lemma negPart_mul_of_nonneg {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : (b * x)⁻ = b * x⁻ := by
  have h : -(b * x) = b * (-x) := by ring
  simpa only [← posPart_neg, h] using posPart_mul_of_nonneg hb (-x)

private lemma abs_add_pow_le (p : ℕ) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
  have h1 : |a + b| ≤ 2 * max |a| |b| :=
    (abs_add_le a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|])
  have h2 : max |a| |b| ^ p ≤ |a| ^ p + |b| ^ p := by
    rcases le_total |a| |b| with hab | hab
    · rw [max_eq_right hab]; linarith [pow_nonneg (abs_nonneg a) p]
    · rw [max_eq_left hab]; linarith [pow_nonneg (abs_nonneg b) p]
  calc
    |a + b| ^ p ≤ (2 * max |a| |b|) ^ p := pow_le_pow_left₀ (abs_nonneg _) h1 p
    _ = (2 : ℝ) ^ p * max |a| |b| ^ p := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by gcongr

private lemma isProb_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    IsProbabilityMeasure (P.map Y) :=
  (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance

/-! ### $L_p$-quantiles and the first-order condition -/

/-- The measure-level $L_p$-quantile functional at order `p` and level `τ` for a law `μ` on `ℝ`.
For `p = 0`, it returns `0`; for `p ≥ 1`, it is the infimum of the points satisfying the
first-order inequality in terms of upper and lower partial moments of order `p - 1`. At `p = 1`,
this equals `μ.quantile τ` for any probability measure `μ`. -/
def measureLpQuantile (p : ℕ) (τ : ℝ) (μ : Measure ℝ) : ℝ :=
  if p = 0 then 0
  else sInf {m : ℝ | τ * (∫ y in Set.Ioi m, (y - m) ^ (p - 1) ∂μ) ≤
    (1 - τ) * (∫ y in Set.Iic m, (m - y) ^ (p - 1) ∂μ)}

/-- The $L_p$-quantile $\rho_{p,\tau}(Y)$ of a real-valued random variable `Y` under `P`. -/
def lpQuantile {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) (τ : ℝ) (Y : Ω → ℝ)
    (P : Measure Ω) : ℝ :=
  measureLpQuantile p τ (P.map Y)

/-- Definitional unfolding of `measureLpQuantile`. -/
theorem measureLpQuantile_def (p : ℕ) (τ : ℝ) (μ : Measure ℝ) :
    measureLpQuantile p τ μ =
      if p = 0 then 0
      else sInf {m : ℝ | τ * (∫ y in Set.Ioi m, (y - m) ^ (p - 1) ∂μ) ≤
        (1 - τ) * (∫ y in Set.Iic m, (m - y) ^ (p - 1) ∂μ)} := rfl

/-- Definitional unfolding of `lpQuantile` in terms of `measureLpQuantile (P.map Y)`. -/
theorem lpQuantile_def {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) (τ : ℝ) (Y : Ω → ℝ)
    (P : Measure Ω) :
    lpQuantile p τ Y P = measureLpQuantile p τ (P.map Y) := rfl

/-- At order `p = 0`, `measureLpQuantile` vanishes identically. -/
@[simp]
theorem measureLpQuantile_zero (τ : ℝ) (μ : Measure ℝ) :
    measureLpQuantile 0 τ μ = 0 := by simp [measureLpQuantile_def]

/-- At order `p = 0`, `lpQuantile` vanishes identically. -/
@[simp]
theorem lpQuantile_zero {Ω : Type*} [MeasurableSpace Ω] (τ : ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    lpQuantile 0 τ Y P = 0 := by simp [lpQuantile_def]

/-- For any probability measure `μ` on `ℝ` and any `τ : ℝ`, `measureLpQuantile 1 τ μ` equals
`μ.quantile τ`. -/
theorem measureLpQuantile_one_eq_quantile (τ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    measureLpQuantile 1 τ μ = μ.quantile τ := by
  rw [measureLpQuantile_def, ite_eq_right (by omega), Measure.quantile_def]
  congr 1; ext m
  simp only [Nat.sub_self, pow_zero, setIntegral_const, smul_eq_mul, mul_one,
    Measure.measureReal_Ioi_eq_one_sub_cdf, ← cdf_eq_real, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- For an a.e.-measurable real-valued random variable `Y` on a probability space and any `τ : ℝ`,
`lpQuantile 1 τ Y P` equals `(P.map Y).quantile τ`. -/
theorem lpQuantile_one_eq_quantile {Ω : Type*} [MeasurableSpace Ω] (τ : ℝ) (Y : Ω → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (hY : AEMeasurable Y P) :
    lpQuantile 1 τ Y P = (P.map Y).quantile τ := by
  have := isProb_map hY; exact measureLpQuantile_one_eq_quantile τ (P.map Y)

private lemma setIntegral_Ioi_sub_pow_eq_posPart {k : ℕ} (hk : 1 ≤ k) (μ : Measure ℝ) (m : ℝ) :
    ∫ y in Set.Ioi m, (y - m) ^ k ∂μ = ∫ y, (y - m)⁺ ^ k ∂μ := by
  have heq : (fun y : ℝ ↦ (y - m)⁺ ^ k) = (Set.Ioi m).indicator (fun y ↦ (y - m) ^ k) := by
    ext y; rcases lt_or_ge m y with hy | hy
    · simp [hy, posPart_eq_self.mpr (sub_nonneg.mpr hy.le)]
    · rw [indicator_of_notMem (not_lt.mpr hy), posPart_eq_zero.mpr (sub_nonpos.mpr hy),
        zero_pow (by omega)]
  rw [heq, integral_indicator measurableSet_Ioi]

private lemma setIntegral_Iic_sub_pow_eq_negPart {k : ℕ} (hk : 1 ≤ k) (μ : Measure ℝ) (m : ℝ) :
    ∫ y in Set.Iic m, (m - y) ^ k ∂μ = ∫ y, (y - m)⁻ ^ k ∂μ := by
  have heq : (fun y : ℝ ↦ (y - m)⁻ ^ k) = (Set.Iic m).indicator (fun y ↦ (m - y) ^ k) := by
    ext y; rcases le_or_gt y m with hy | hy
    · simp [hy]
    · rw [indicator_of_notMem (not_le.mpr hy), negPart_eq_zero.mpr (sub_nonneg.mpr hy.le),
        zero_pow (by omega)]
  rw [heq, integral_indicator measurableSet_Iic]

private lemma integrable_posPart_sub_pow {k : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ k) μ) (m : ℝ) :
    Integrable (fun y : ℝ ↦ (y - m)⁺ ^ k) μ := by
  have hmeas : Continuous (fun y : ℝ ↦ (y - m)⁺ ^ k) := by simp_rw [posPart_def]; fun_prop
  refine ((hμ.add (integrable_const (|m| ^ k))).const_mul ((2 : ℝ) ^ k)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (posPart_nonneg _) k)]
  exact (pow_le_pow_left₀ (posPart_nonneg _) (sup_le (le_abs_self _) (abs_nonneg _)) k).trans
    (by simpa only [Pi.add_apply, sub_eq_add_neg, abs_neg] using abs_add_pow_le k y (-m))

private lemma integrable_negPart_sub_pow {k : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ k) μ) (m : ℝ) :
    Integrable (fun y : ℝ ↦ (y - m)⁻ ^ k) μ := by
  have hmeas : Continuous (fun y : ℝ ↦ (y - m)⁻ ^ k) := by simp_rw [negPart_def]; fun_prop
  refine ((hμ.add (integrable_const (|m| ^ k))).const_mul ((2 : ℝ) ^ k)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (negPart_nonneg _) k)]
  exact (pow_le_pow_left₀ (negPart_nonneg _) (sup_le (neg_le_abs _) (abs_nonneg _)) k).trans
    (by simpa only [Pi.add_apply, sub_eq_add_neg, abs_neg] using abs_add_pow_le k y (-m))

private lemma isProbabilityMeasure_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.neg := by
  rw [Measure.neg_def]; exact isProb_map measurable_neg.aemeasurable

private lemma integrable_abs_pow_neg {k : ℕ} {μ : Measure ℝ}
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ k) μ) :
    Integrable (fun y : ℝ ↦ |y| ^ k) μ.neg := by
  rw [Measure.neg_def, integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
  simpa only [Function.comp_def, abs_neg] using hμ

private lemma integral_posPart_sub_pow_neg (k : ℕ) (μ : Measure ℝ) (m : ℝ) :
    ∫ z, (z - m)⁺ ^ k ∂μ.neg = ∫ y, (y - (-m))⁻ ^ k ∂μ := by
  have hmeas : Continuous (fun z : ℝ ↦ (z - m)⁺ ^ k) := by simp_rw [posPart_def]; fun_prop
  rw [Measure.neg_def, integral_map measurable_neg.aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [show -y - m = -(y - (-m)) by ring, posPart_neg]

private lemma integral_negPart_sub_pow_neg (k : ℕ) (μ : Measure ℝ) (m : ℝ) :
    ∫ z, (z - m)⁻ ^ k ∂μ.neg = ∫ y, (y - (-m))⁺ ^ k ∂μ := by
  have hmeas : Continuous (fun z : ℝ ↦ (z - m)⁻ ^ k) := by simp_rw [negPart_def]; fun_prop
  rw [Measure.neg_def, integral_map measurable_neg.aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [show -y - m = -(y - (-m)) by ring, negPart_neg]

private def focDiff (k : ℕ) (τ : ℝ) (μ : Measure ℝ) (m : ℝ) : ℝ :=
  τ * (∫ y, (y - m)⁺ ^ k ∂μ) - (1 - τ) * (∫ y, (y - m)⁻ ^ k ∂μ)

private lemma focDiff_eq_integral {k : ℕ} (τ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ k) μ) (m : ℝ) :
    focDiff k τ μ m = ∫ y, (τ * (y - m)⁺ ^ k - (1 - τ) * (y - m)⁻ ^ k) ∂μ := by
  rw [focDiff, ← integral_const_mul, ← integral_const_mul,
    integral_sub ((integrable_posPart_sub_pow hμ m).const_mul τ)
      ((integrable_negPart_sub_pow hμ m).const_mul (1 - τ))]

private lemma strictAnti_focDiff {k : ℕ} (hk : 1 ≤ k) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun y : ℝ ↦ |y| ^ k) μ) :
    StrictAnti (focDiff k τ μ) := by
  intro m₁ m₂ hm
  let f₁ : ℝ → ℝ := fun y ↦ τ * (y - m₁)⁺ ^ k - (1 - τ) * (y - m₁)⁻ ^ k
  let f₂ : ℝ → ℝ := fun y ↦ τ * (y - m₂)⁺ ^ k - (1 - τ) * (y - m₂)⁻ ^ k
  have hf₁ : Integrable f₁ μ := ((integrable_posPart_sub_pow hμ m₁).const_mul τ).sub
    ((integrable_negPart_sub_pow hμ m₁).const_mul (1 - τ))
  have hf₂ : Integrable f₂ μ := ((integrable_posPart_sub_pow hμ m₂).const_mul τ).sub
    ((integrable_negPart_sub_pow hμ m₂).const_mul (1 - τ))
  have hpt : ∀ y : ℝ, f₂ y < f₁ y := fun y ↦
    strictMono_focPointwise hk hτ (show y - m₂ < y - m₁ by linarith)
  have hpos : 0 < ∫ y, (f₁ y - f₂ y) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ sub_nonneg.mpr (hpt y).le) (hf₁.sub hf₂)]
    have hsupp : Function.support (fun y ↦ f₁ y - f₂ y) = Set.univ := by
      ext y; simp [(sub_pos.mpr (hpt y)).ne']
    rw [hsupp, measure_univ]; exact one_pos
  rw [focDiff_eq_integral τ hμ m₁, focDiff_eq_integral τ hμ m₂, integral_sub hf₁ hf₂] at *
  linarith

private lemma continuous_focDiff {k : ℕ} (τ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ k) μ) :
    Continuous (focDiff k τ μ) := by
  rw [show focDiff k τ μ = fun m ↦ ∫ y, (τ * (y - m)⁺ ^ k - (1 - τ) * (y - m)⁻ ^ k) ∂μ from
      funext (focDiff_eq_integral τ hμ), continuous_iff_continuousAt]
  intro m₀
  let bound : ℝ → ℝ := fun y ↦ (|τ| + |1 - τ|) * ((2 : ℝ) ^ k * (|y| ^ k + (|m₀| + 1) ^ k))
  have hbound : Integrable bound μ :=
    ((hμ.add (integrable_const ((|m₀| + 1) ^ k))).const_mul _).const_mul _
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound ?_
  · filter_upwards with m
    exact (by simp_rw [posPart_def, negPart_def]; fun_prop :
      Continuous fun y : ℝ ↦ τ * (y - m)⁺ ^ k - (1 - τ) * (y - m)⁻ ^ k).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : m₀ - 1 < m₀) (by linarith : m₀ < m₀ + 1)]
      with m hm
    refine ae_of_all _ fun y ↦ ?_
    have hmabs : |m| ≤ |m₀| + 1 := abs_le.mpr
      ⟨by linarith [neg_abs_le m₀, hm.1], by linarith [le_abs_self m₀, hm.2]⟩
    have hpow : |y - m| ^ k ≤ (2 : ℝ) ^ k * (|y| ^ k + (|m₀| + 1) ^ k) :=
      (show |y - m| ^ k ≤ (2 : ℝ) ^ k * (|y| ^ k + |m| ^ k) by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_pow_le k y (-m)).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) hmabs k) _) (by positivity))
    calc
      ‖τ * (y - m)⁺ ^ k - (1 - τ) * (y - m)⁻ ^ k‖
          ≤ |τ| * (y - m)⁺ ^ k + |1 - τ| * (y - m)⁻ ^ k := (norm_sub_le _ _).trans_eq <| by
        simp [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (negPart_nonneg _)]
      _ ≤ (|τ| + |1 - τ|) * |y - m| ^ k := by
        rw [add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (posPart_nonneg _)
            (sup_le (le_abs_self _) (abs_nonneg _)) k) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (negPart_nonneg _)
            (sup_le (neg_le_abs _) (abs_nonneg _)) k) (abs_nonneg _))
      _ ≤ bound y := by dsimp [bound]; gcongr
  · refine ae_of_all _ fun y ↦ (by simp_rw [posPart_def, negPart_def]; fun_prop :
      Continuous fun m : ℝ ↦ τ * (y - m)⁺ ^ k - (1 - τ) * (y - m)⁻ ^ k).continuousAt

private lemma exists_pos_focDiff {k : ℕ} (hk : 1 ≤ k) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun y : ℝ ↦ |y| ^ k) μ) :
    ∃ m : ℝ, 0 < focDiff k τ μ m := by
  obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds
    (show (0 : ℝ) < 1 / 2 by norm_num)))
  let M : ℝ := max (-M₀) 0
  have hcdfM : cdf μ (-M) ≤ 1 / 2 := (hM₀ (-M) (by linarith [le_max_left (-M₀) 0])).le
  have hmass : 1 / 2 ≤ μ.real (Set.Ici (-M)) := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    have hle : μ.real (Set.Iio (-M)) ≤ cdf μ (-M) := by
      rw [cdf_eq_real]; exact measureReal_mono Set.Iio_subset_Iic_self
    linarith
  let K : ℝ := ∫ y, |y| ^ k ∂μ
  let m : ℝ := -(M + 1 + 2 * (1 - τ) * K / τ)
  have hK0 : 0 ≤ K := integral_nonneg fun y ↦ pow_nonneg (abs_nonneg y) k
  have hterm0 : 0 ≤ 2 * (1 - τ) * K / τ := by
    have : 0 < τ := hτ.1; have : 0 ≤ 1 - τ := (sub_pos.mpr hτ.2).le; positivity
  have hm0 : m ≤ 0 := by dsimp [m]; linarith [le_max_right (-M₀) 0]
  have hneg_bd : ∫ y, (y - m)⁻ ^ k ∂μ ≤ K := by
    refine integral_mono (integrable_negPart_sub_pow hμ m) hμ fun y ↦
      pow_le_pow_left₀ (negPart_nonneg _) ?_ k
    rcases le_or_gt y m with hy | hy
    · rw [negPart_eq_neg.mpr (sub_nonpos.mpr hy), abs_of_nonpos (hy.trans hm0)]; linarith
    · rw [negPart_eq_zero.mpr (sub_nonneg.mpr hy.le)]; exact abs_nonneg y
  have hpow_ge : 1 + 2 * (1 - τ) * K / τ ≤ (-M - m) ^ k :=
    (show -M - m = 1 + 2 * (1 - τ) * K / τ by dsimp [m]; ring) ▸
      (pow_one (-M - m)).symm.trans_le (pow_le_pow_right₀ (by linarith) hk)
  have hpos_bd : (1 / 2 : ℝ) * (1 + 2 * (1 - τ) * K / τ) ≤ ∫ y, (y - m)⁺ ^ k ∂μ := by
    have hset : ∫ y in Set.Ici (-M), (-M - m) ^ k ∂μ ≤
        ∫ y in Set.Ici (-M), (y - m)⁺ ^ k ∂μ := by
      refine setIntegral_mono_on (integrable_const _)
        (integrable_posPart_sub_pow hμ m).integrableOn measurableSet_Ici fun y hy ↦
        pow_le_pow_left₀ (by linarith) ?_ k
      rw [posPart_eq_self.mpr (by linarith [mem_Ici.mp hy])]; linarith [mem_Ici.mp hy]
    rw [setIntegral_const, smul_eq_mul] at hset
    exact (mul_le_mul hmass hpow_ge (by linarith) measureReal_nonneg).trans
      (hset.trans (setIntegral_le_integral (integrable_posPart_sub_pow hμ m)
        (ae_of_all _ fun y ↦ pow_nonneg (posPart_nonneg _) k)))
  refine ⟨m, ?_⟩
  rw [focDiff]
  have hcalc : τ * ((1 / 2 : ℝ) * (1 + 2 * (1 - τ) * K / τ)) = τ / 2 + (1 - τ) * K := by
    field_simp [hτ.1.ne']
  have h1 := hcalc ▸ mul_le_mul_of_nonneg_left hpos_bd hτ.1.le
  have h2 := mul_le_mul_of_nonneg_left hneg_bd (sub_pos.mpr hτ.2).le
  linarith [hτ.1]

private lemma exists_neg_focDiff {k : ℕ} (hk : 1 ≤ k) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun y : ℝ ↦ |y| ^ k) μ) :
    ∃ m : ℝ, focDiff k τ μ m < 0 := by
  have hprob_neg := isProbabilityMeasure_neg μ
  obtain ⟨m, hm⟩ := exists_pos_focDiff hk ⟨sub_pos.mpr hτ.2, by linarith [hτ.1]⟩
    (integrable_abs_pow_neg hμ)
  refine ⟨-m, ?_⟩
  rw [focDiff, integral_posPart_sub_pow_neg, integral_negPart_sub_pow_neg] at hm
  rw [focDiff]; linarith

/-- Existence and uniqueness of the solution to the first-order condition for a probability
measure `μ` with finite `(p - 1)`-th absolute moment when `2 ≤ p` and `τ ∈ (0, 1)`. -/
theorem existsUnique_foc_measureLpQuantile {p : ℕ} (hp : 2 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) :
    ∃! m : ℝ, τ * (∫ y, (y - m)⁺ ^ (p - 1) ∂μ) = (1 - τ) * (∫ y, (y - m)⁻ ^ (p - 1) ∂μ) := by
  have hk : 1 ≤ p - 1 := by omega
  obtain ⟨m₁, hm₁⟩ := exists_pos_focDiff hk hτ hμ
  obtain ⟨m₂, hm₂⟩ := exists_neg_focDiff hk hτ hμ
  have hanti := strictAnti_focDiff hk hτ hμ
  have hm₁₂ : m₁ ≤ m₂ := by by_contra hlt; have := hanti (lt_of_not_ge hlt); linarith
  obtain ⟨m, _, hm0⟩ := intermediate_value_Icc' hm₁₂ (continuous_focDiff τ hμ).continuousOn
    ⟨hm₂.le, hm₁.le⟩
  exact ⟨m, sub_eq_zero.mp hm0, fun m' hm' ↦ hanti.injective ((sub_eq_zero.mpr hm').trans hm0.symm)⟩

/-- First-order characterization of `measureLpQuantile`: for `2 ≤ p`, `τ ∈ (0, 1)`, and a
probability measure `μ` with finite `(p - 1)`-th absolute moment, `measureLpQuantile p τ μ = m`
iff `m` solves the first-order equality. -/
theorem measureLpQuantile_eq_iff_foc {p : ℕ} (hp : 2 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) (m : ℝ) :
    measureLpQuantile p τ μ = m ↔
      τ * (∫ y, (y - m)⁺ ^ (p - 1) ∂μ) = (1 - τ) * (∫ y, (y - m)⁻ ^ (p - 1) ∂μ) := by
  have hk : 1 ≤ p - 1 := by omega
  obtain ⟨m₀, hm₀, huniq⟩ := existsUnique_foc_measureLpQuantile hp hτ μ hμ
  have hanti := strictAnti_focDiff hk hτ hμ
  have hm₀0 : focDiff (p - 1) τ μ m₀ = 0 := sub_eq_zero.mpr hm₀
  have hset : {u : ℝ | τ * (∫ y in Set.Ioi u, (y - u) ^ (p - 1) ∂μ) ≤
      (1 - τ) * (∫ y in Set.Iic u, (u - y) ^ (p - 1) ∂μ)} = Set.Ici m₀ := by
    ext u
    rw [mem_ofPred_eq, setIntegral_Ioi_sub_pow_eq_posPart hk,
      setIntegral_Iic_sub_pow_eq_negPart hk, mem_Ici, ← sub_nonpos]
    change focDiff (p - 1) τ μ u ≤ 0 ↔ m₀ ≤ u
    rw [← hm₀0]; exact hanti.le_iff_ge
  have hval : measureLpQuantile p τ μ = m₀ := by
    rw [measureLpQuantile_def, ite_eq_right (by omega), hset, csInf_Ici]
  rw [hval]
  exact ⟨fun h ↦ h ▸ hm₀, fun h ↦ (huniq m h).symm⟩

private lemma integrable_abs_pow_map_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (k : ℕ) :
    Integrable (fun y : ℝ ↦ |y| ^ k) (P.map Y) ↔ Integrable (fun ω ↦ |Y ω| ^ k) P :=
  integrable_map_measure (by fun_prop) hY

private lemma integral_posPart_sub_pow_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (k : ℕ) (m : ℝ) :
    ∫ y : ℝ, (y - m)⁺ ^ k ∂(P.map Y) = ∫ ω, (Y ω - m)⁺ ^ k ∂P :=
  integral_map hY (by simp_rw [posPart_def]; fun_prop : Continuous _).aestronglyMeasurable

private lemma integral_negPart_sub_pow_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (k : ℕ) (m : ℝ) :
    ∫ y : ℝ, (y - m)⁻ ^ k ∂(P.map Y) = ∫ ω, (Y ω - m)⁻ ^ k ∂P :=
  integral_map hY (by simp_rw [negPart_def]; fun_prop : Continuous _).aestronglyMeasurable

/-- Existence and uniqueness of the solution to the first-order condition for an a.e.-measurable
real-valued random variable `Y` with integrable `|Y| ^ (p - 1)` when `2 ≤ p` and `τ ∈ (0, 1)`. -/
theorem existsUnique_foc_lpQuantile {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 2 ≤ p)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P) :
    ∃! m : ℝ, τ * (∫ ω, (Y ω - m)⁺ ^ (p - 1) ∂P) =
      (1 - τ) * (∫ ω, (Y ω - m)⁻ ^ (p - 1) ∂P) := by
  have := isProb_map hY
  simpa only [integral_posPart_sub_pow_map hY, integral_negPart_sub_pow_map hY] using
    existsUnique_foc_measureLpQuantile hp hτ (P.map Y) ((integrable_abs_pow_map_iff hY _).mpr hint)

/-- First-order characterization of `lpQuantile`: for `2 ≤ p`, `τ ∈ (0, 1)`, an a.e.-measurable
`Y`, and integrable `|Y| ^ (p - 1)`, `lpQuantile p τ Y P = m` iff `m` solves the first-order
equality. -/
theorem lpQuantile_eq_iff_foc {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 2 ≤ p)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P) (m : ℝ) :
    lpQuantile p τ Y P = m ↔
      τ * (∫ ω, (Y ω - m)⁺ ^ (p - 1) ∂P) = (1 - τ) * (∫ ω, (Y ω - m)⁻ ^ (p - 1) ∂P) := by
  have := isProb_map hY
  rw [lpQuantile_def, measureLpQuantile_eq_iff_foc hp hτ (P.map Y)
    ((integrable_abs_pow_map_iff hY _).mpr hint) m,
    integral_posPart_sub_pow_map hY, integral_negPart_sub_pow_map hY]

/-- Set-integral first-order characterization of `measureLpQuantile` for all `1 ≤ p` and
`τ ∈ (0, 1)` when `cdf μ` is continuous and strictly increasing and `|y| ^ (p - 1)` is
`μ`-integrable. -/
theorem measureLpQuantile_eq_iff_setIntegral_foc {p : ℕ} (hp : 1 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hmono : StrictMono (cdf μ))
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) (m : ℝ) :
    measureLpQuantile p τ μ = m ↔
      τ * (∫ y in Set.Ioi m, (y - m) ^ (p - 1) ∂μ) =
        (1 - τ) * (∫ y in Set.Iic m, (m - y) ^ (p - 1) ∂μ) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [measureLpQuantile_one_eq_quantile]
    simp only [Nat.sub_self, pow_zero, setIntegral_const, smul_eq_mul, mul_one,
      Measure.measureReal_Ioi_eq_one_sub_cdf, ← cdf_eq_real]
    have hiff : τ * (1 - cdf μ m) = (1 - τ) * cdf μ m ↔ cdf μ m = τ := by
      constructor <;> intro h <;> linarith
    rw [hiff]
    exact ⟨fun h ↦ h ▸ Measure.cdf_quantile μ hcont hτ.1 hτ.2,
      fun h ↦ Measure.quantile_eq_of_cdf_eq μ (hmono.strictMonoOn _) h hτ⟩
  · have hk : 1 ≤ p - 1 := by omega
    rw [setIntegral_Ioi_sub_pow_eq_posPart hk, setIntegral_Iic_sub_pow_eq_negPart hk]
    exact measureLpQuantile_eq_iff_foc hp2 hτ μ hμ m

/-- Set-integral first-order characterization of `lpQuantile` for all `1 ≤ p` and `τ ∈ (0, 1)`
when `Y` is a.e.-measurable, `cdf (P.map Y)` is continuous and strictly increasing, and
`|Y| ^ (p - 1)` is `P`-integrable. -/
theorem lpQuantile_eq_iff_setIntegral_foc {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 1 ≤ p)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hcont : Continuous (cdf (P.map Y)))
    (hmono : StrictMono (cdf (P.map Y))) (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P)
    (m : ℝ) :
    lpQuantile p τ Y P = m ↔
      τ * (∫ ω in {ω | m < Y ω}, (Y ω - m) ^ (p - 1) ∂P) =
        (1 - τ) * (∫ ω in {ω | Y ω ≤ m}, (m - Y ω) ^ (p - 1) ∂P) := by
  have := isProb_map hY
  have h1 : ∫ y in Set.Ioi m, (y - m) ^ (p - 1) ∂(P.map Y) =
      ∫ ω in {ω | m < Y ω}, (Y ω - m) ^ (p - 1) ∂P :=
    setIntegral_map measurableSet_Ioi
      ((continuous_id.sub continuous_const).pow (p - 1)).aestronglyMeasurable hY
  have h2 : ∫ y in Set.Iic m, (m - y) ^ (p - 1) ∂(P.map Y) =
      ∫ ω in {ω | Y ω ≤ m}, (m - Y ω) ^ (p - 1) ∂P :=
    setIntegral_map measurableSet_Iic
      ((continuous_const.sub continuous_id).pow (p - 1)).aestronglyMeasurable hY
  rw [lpQuantile_def, measureLpQuantile_eq_iff_setIntegral_foc hp hτ (P.map Y) hcont hmono
    ((integrable_abs_pow_map_iff hY _).mpr hint) m, h1, h2]

/-! ### Score minimization -/

private lemma integrable_abs_pow_sub_one_of_integrable_abs_pow {p : ℕ} (hp : 1 ≤ p)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable (fun y : ℝ ↦ |y| ^ p) μ) :
    Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ := by
  refine ((integrable_const (1 : ℝ)).add hμ).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg y) _)]
  dsimp only [Pi.add_apply]
  rcases le_or_gt |y| 1 with hy | hy
  · linarith [pow_le_one₀ (abs_nonneg y) hy (n := p - 1), pow_nonneg (abs_nonneg y) p]
  · linarith [pow_le_pow_right₀ hy.le (by omega : p - 1 ≤ p)]

/-- Strict score optimality of `measureLpQuantile`: for `2 ≤ p`, `τ ∈ (0, 1)`, and a
probability measure `μ` with finite `p`-th absolute moment, any `m ≠ measureLpQuantile p τ μ`
strictly increases the expected asymmetric power loss. -/
theorem expected_asymmetricPowerLoss_lt_of_ne_measure {p : ℕ} (hp : 2 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ p) μ) {m : ℝ} (hm : m ≠ measureLpQuantile p τ μ) :
    ∫ y, asymmetricPowerLoss p τ (y - measureLpQuantile p τ μ) ∂μ <
      ∫ y, asymmetricPowerLoss p τ (y - m) ∂μ := by
  set m₀ := measureLpQuantile p τ μ
  have hk : 1 ≤ p - 1 := by omega
  have hμ_prev : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ :=
    integrable_abs_pow_sub_one_of_integrable_abs_pow (by omega) hμ
  have hfoc : focDiff (p - 1) τ μ m₀ = 0 :=
    sub_eq_zero.mpr ((measureLpQuantile_eq_iff_foc hp hτ μ hμ_prev m₀).mp rfl)
  let d : ℝ → ℝ := fun y ↦
    -(p : ℝ) * (τ * (y - m₀)⁺ ^ (p - 1) - (1 - τ) * (y - m₀)⁻ ^ (p - 1))
  let diff : ℝ → ℝ := fun y ↦
    asymmetricPowerLoss p τ (y - m) - asymmetricPowerLoss p τ (y - m₀) - d y * (m - m₀)
  have hdiff_pos : ∀ y : ℝ, 0 < diff y := by
    intro y
    let φ : ℝ → ℝ := fun u ↦ asymmetricPowerLoss p τ (y - u)
    let φ' : ℝ → ℝ := fun u ↦
      -(p : ℝ) * (τ * (y - u)⁺ ^ (p - 1) - (1 - τ) * (y - u)⁻ ^ (p - 1))
    have hcont : Continuous φ :=
      (continuous_asymmetricPowerLoss p τ).comp (continuous_const.sub continuous_id)
    have hp_neg : -(p : ℝ) < 0 := neg_lt_zero.mpr (by positivity)
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont.continuousOn
        fun u _ ↦ hasDerivAt_asymmetricPowerLoss_sub hp τ y u
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      have hlin : φ m₀ - φ m < d y * (m₀ - m) := hslope ▸ mul_lt_mul_of_pos_right
        (mul_lt_mul_of_neg_left (strictMono_focPointwise hk hτ (by linarith [hc.2])) hp_neg)
        (sub_pos.mpr hlt)
      dsimp [diff, φ]; linarith
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hgt hcont.continuousOn
        fun u _ ↦ hasDerivAt_asymmetricPowerLoss_sub hp τ y u
      rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope
      have hlin : d y * (m - m₀) < φ m - φ m₀ := hslope ▸ mul_lt_mul_of_pos_right
        (mul_lt_mul_of_neg_left (strictMono_focPointwise hk hτ (by linarith [hc.1])) hp_neg)
        (sub_pos.mpr hgt)
      dsimp [diff, φ]; linarith
  have hf_int : Integrable (fun y ↦ asymmetricPowerLoss p τ (y - m₀)) μ :=
    (integrable_asymmetricPowerLoss_iff aemeasurable_id (by omega) hτ m₀).mpr hμ
  have hg_int : Integrable (fun y ↦ asymmetricPowerLoss p τ (y - m)) μ :=
    (integrable_asymmetricPowerLoss_iff aemeasurable_id (by omega) hτ m).mpr hμ
  have hd_int : Integrable d μ :=
    (((integrable_posPart_sub_pow hμ_prev m₀).const_mul τ).sub
      ((integrable_negPart_sub_pow hμ_prev m₀).const_mul (1 - τ))).const_mul (-(p : ℝ))
  have hint_pos : 0 < ∫ y, diff y ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hdiff_pos y).le)
      ((hg_int.sub hf_int).sub (hd_int.mul_const _))]
    have hsupp : Function.support diff = Set.univ := by ext y; simp [(hdiff_pos y).ne']
    rw [hsupp, measure_univ]; exact one_pos
  have hd_zero : ∫ y, d y ∂μ = 0 := by
    dsimp [d]
    rw [integral_const_mul, integral_sub ((integrable_posPart_sub_pow hμ_prev m₀).const_mul τ)
      ((integrable_negPart_sub_pow hμ_prev m₀).const_mul (1 - τ)), integral_const_mul,
      integral_const_mul]
    exact (show -(p : ℝ) * focDiff (p - 1) τ μ m₀ = 0 by rw [hfoc, mul_zero])
  have hs₁ := integral_sub (hg_int.sub hf_int) (hd_int.mul_const (m - m₀))
  simp only [Pi.sub_apply] at hs₁
  change 0 < ∫ y, (asymmetricPowerLoss p τ (y - m) - asymmetricPowerLoss p τ (y - m₀) -
    d y * (m - m₀)) ∂μ at hint_pos
  rw [hs₁, integral_sub hg_int hf_int, integral_mul_const,
    hd_zero, zero_mul, sub_zero] at hint_pos
  linarith

/-- Global score minimization for `measureLpQuantile` over `ℝ` when `2 ≤ p`, `τ ∈ (0, 1)`, and
`μ` is a probability measure with finite `p`-th absolute moment. -/
theorem isMinOn_expected_asymmetricPowerLoss_measure {p : ℕ} (hp : 2 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ p) μ) :
    IsMinOn (fun m : ℝ ↦ ∫ y, asymmetricPowerLoss p τ (y - m) ∂μ) Set.univ
      (measureLpQuantile p τ μ) := fun m _ ↦
  (eq_or_ne m _).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
    (expected_asymmetricPowerLoss_lt_of_ne_measure hp hτ μ hμ hne).le

private lemma integral_asymmetricPowerLoss_sub_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (p : ℕ) (τ m : ℝ) :
    ∫ y, asymmetricPowerLoss p τ (y - m) ∂(P.map Y) =
      ∫ ω, asymmetricPowerLoss p τ (Y ω - m) ∂P :=
  integral_map hY ((measurable_asymmetricPowerLoss p τ).comp
    (measurable_id.sub_const _)).aestronglyMeasurable

/-- Strict score optimality of `lpQuantile`: for `2 ≤ p`, `τ ∈ (0, 1)`, an a.e.-measurable `Y`
with integrable `|Y| ^ p`, any `m ≠ lpQuantile p τ Y P` has strictly larger expected loss. -/
theorem expected_asymmetricPowerLoss_lt_of_ne {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (hp : 2 ≤ p) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    (hint : Integrable (fun ω ↦ |Y ω| ^ p) P) {m : ℝ} (hm : m ≠ lpQuantile p τ Y P) :
    ∫ ω, asymmetricPowerLoss p τ (Y ω - lpQuantile p τ Y P) ∂P <
      ∫ ω, asymmetricPowerLoss p τ (Y ω - m) ∂P := by
  have := isProb_map hY
  simpa only [← lpQuantile_def, integral_asymmetricPowerLoss_sub_map hY] using
    expected_asymmetricPowerLoss_lt_of_ne_measure hp hτ (P.map Y)
      ((integrable_abs_pow_map_iff hY p).mpr hint) hm

/-- Global score minimization for `lpQuantile` over `ℝ` when `2 ≤ p`, `τ ∈ (0, 1)`, `Y` is
a.e.-measurable, and `|Y| ^ p` is integrable. -/
theorem isMinOn_expected_asymmetricPowerLoss {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (hp : 2 ≤ p) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    (hint : Integrable (fun ω ↦ |Y ω| ^ p) P) :
    IsMinOn (fun m : ℝ ↦ ∫ ω, asymmetricPowerLoss p τ (Y ω - m) ∂P) Set.univ
      (lpQuantile p τ Y P) := fun m _ ↦
  (eq_or_ne m _).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
    (expected_asymmetricPowerLoss_lt_of_ne hp hτ Y P hY hint hne).le

private lemma asymmetricPowerLoss_one_subgrad_nonneg (τ y m₀ m : ℝ) :
    0 ≤ asymmetricPowerLoss 1 τ (y - m) - asymmetricPowerLoss 1 τ (y - m₀) -
      ((if y ≤ m₀ then (1 : ℝ) else 0) - τ) * (m - m₀) := by
  have h1 : (0 : ℕ) < 1 := Nat.one_pos
  rcases le_or_gt y m₀ with hy0 | hy0 <;> rcases le_or_gt y m with hym | hym
  · rw [asymmetricPowerLoss_of_nonpos h1 τ (sub_nonpos.mpr hym),
      asymmetricPowerLoss_of_nonpos h1 τ (sub_nonpos.mpr hy0), ite_eq_left hy0]; linarith
  · rw [asymmetricPowerLoss_of_nonneg h1 τ (sub_nonneg.mpr hym.le),
      asymmetricPowerLoss_of_nonpos h1 τ (sub_nonpos.mpr hy0), ite_eq_left hy0]; linarith
  · rw [asymmetricPowerLoss_of_nonpos h1 τ (sub_nonpos.mpr hym),
      asymmetricPowerLoss_of_nonneg h1 τ (sub_nonneg.mpr hy0.le),
      ite_eq_right (not_le.mpr hy0)]; linarith
  · rw [asymmetricPowerLoss_of_nonneg h1 τ (sub_nonneg.mpr hym.le),
      asymmetricPowerLoss_of_nonneg h1 τ (sub_nonneg.mpr hy0.le),
      ite_eq_right (not_le.mpr hy0)]; linarith

private lemma asymmetricPowerLoss_one_subgrad_pos_of_lt {τ y m₀ m : ℝ}
    (hy : y ∈ Set.Ioo m₀ m) :
    0 < asymmetricPowerLoss 1 τ (y - m) - asymmetricPowerLoss 1 τ (y - m₀) -
      ((if y ≤ m₀ then (1 : ℝ) else 0) - τ) * (m - m₀) := by
  rw [asymmetricPowerLoss_of_nonpos Nat.one_pos τ (sub_nonpos.mpr hy.2.le),
    asymmetricPowerLoss_of_nonneg Nat.one_pos τ (sub_nonneg.mpr hy.1.le),
    ite_eq_right (not_le.mpr hy.1)]; linarith [hy.2]

private lemma asymmetricPowerLoss_one_subgrad_pos_of_gt {τ y m₀ m : ℝ}
    (hy : y ∈ Set.Ioo m m₀) :
    0 < asymmetricPowerLoss 1 τ (y - m) - asymmetricPowerLoss 1 τ (y - m₀) -
      ((if y ≤ m₀ then (1 : ℝ) else 0) - τ) * (m - m₀) := by
  rw [asymmetricPowerLoss_of_nonneg Nat.one_pos τ (sub_nonneg.mpr hy.1.le),
    asymmetricPowerLoss_of_nonpos Nat.one_pos τ (sub_nonpos.mpr hy.2.le),
    ite_eq_left hy.2.le]; linarith [hy.1]

/-- Strict score optimality at `p = 1` (measure form): for `τ ∈ (0, 1)` and an integrable
probability measure `μ` with continuous and strictly increasing `cdf μ`, any
`m ≠ measureLpQuantile 1 τ μ` strictly increases the expected `p = 1` asymmetric loss. -/
theorem expected_asymmetricPowerLoss_one_lt_of_ne_measure {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hmono : StrictMono (cdf μ)) (hμ : Integrable id μ)
    {m : ℝ} (hm : m ≠ measureLpQuantile 1 τ μ) :
    ∫ y, asymmetricPowerLoss 1 τ (y - measureLpQuantile 1 τ μ) ∂μ <
      ∫ y, asymmetricPowerLoss 1 τ (y - m) ∂μ := by
  set m₀ := measureLpQuantile 1 τ μ
  have hcdf0 : cdf μ m₀ = τ := by
    dsimp [m₀]; rw [measureLpQuantile_one_eq_quantile]; exact Measure.cdf_quantile μ hcont hτ.1 hτ.2
  have hμ1 : Integrable (fun y : ℝ ↦ |y| ^ 1) μ := by simpa only [pow_one, id_eq] using hμ.abs
  have hf_int : Integrable (fun y ↦ asymmetricPowerLoss 1 τ (y - m₀)) μ :=
    (integrable_asymmetricPowerLoss_iff aemeasurable_id Nat.one_pos hτ m₀).mpr hμ1
  have hg_int : Integrable (fun y ↦ asymmetricPowerLoss 1 τ (y - m)) μ :=
    (integrable_asymmetricPowerLoss_iff aemeasurable_id Nat.one_pos hτ m).mpr hμ1
  let s : ℝ → ℝ := fun y ↦ (if y ≤ m₀ then (1 : ℝ) else 0) - τ
  have hs_eq : s = (Set.Iic m₀).indicator (fun _ ↦ (1 : ℝ)) - fun _ ↦ τ := by
    ext y; by_cases hy : y ≤ m₀ <;> simp [s, indicator, hy]
  have hs_int : Integrable s μ :=
    hs_eq ▸ ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).sub (integrable_const τ)
  have hs_zero : ∫ y, s y ∂μ = 0 := by
    rw [hs_eq]; simp only [Pi.sub_apply]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (integrable_const τ), integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
      mul_one, ← cdf_eq_real, integral_const, smul_eq_mul, probReal_univ, one_mul, hcdf0, sub_self]
  let diff : ℝ → ℝ := fun y ↦
    asymmetricPowerLoss 1 τ (y - m) - asymmetricPowerLoss 1 τ (y - m₀) - s y * (m - m₀)
  have hIoo_pos : ∀ {a b : ℝ}, a < b → 0 < μ (Set.Ioo a b) := fun {a b} hab ↦ by
    have hIoc : 0 < μ (Set.Ioc a b) := (Measure.measure_Ioc_pos_iff_cdf_lt μ).mpr (hmono hab)
    have hsing : μ {b} = 0 := (Measure.continuousAt_cdf_iff μ b).mp hcont.continuousAt
    have hle := (measure_mono fun x (hx : x ∈ Set.Ioc a b) ↦
      (eq_or_lt_of_le hx.2).elim Or.inr fun h ↦ Or.inl ⟨hx.1, h⟩).trans
      (measure_union_le (μ := μ) (Set.Ioo a b) {b})
    rw [hsing, add_zero] at hle; exact hIoc.trans_le hle
  have hint_pos : 0 < ∫ y, diff y ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ asymmetricPowerLoss_one_subgrad_nonneg τ y m₀ m)
      ((hg_int.sub hf_int).sub (hs_int.mul_const _))]
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · exact (hIoo_pos hlt).trans_le (measure_mono fun y hy ↦
        (asymmetricPowerLoss_one_subgrad_pos_of_gt hy).ne')
    · exact (hIoo_pos hgt).trans_le (measure_mono fun y hy ↦
        (asymmetricPowerLoss_one_subgrad_pos_of_lt hy).ne')
  have hs₁ := integral_sub (hg_int.sub hf_int) (hs_int.mul_const (m - m₀))
  simp only [Pi.sub_apply] at hs₁
  change 0 < ∫ y, (asymmetricPowerLoss 1 τ (y - m) - asymmetricPowerLoss 1 τ (y - m₀) -
    s y * (m - m₀)) ∂μ at hint_pos
  rw [hs₁, integral_sub hg_int hf_int, integral_mul_const,
    hs_zero, zero_mul, sub_zero] at hint_pos
  linarith

/-- Strict score optimality at `p = 1`: for `τ ∈ (0, 1)`, an integrable a.e.-measurable `Y`
with continuous and strictly increasing `cdf (P.map Y)`, any `m ≠ lpQuantile 1 τ Y P` strictly
increases the expected `p = 1` asymmetric loss. -/
theorem expected_asymmetricPowerLoss_one_lt_of_ne {Ω : Type*} [MeasurableSpace Ω] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hcont : Continuous (cdf (P.map Y)))
    (hmono : StrictMono (cdf (P.map Y))) (hint : Integrable Y P)
    {m : ℝ} (hm : m ≠ lpQuantile 1 τ Y P) :
    ∫ ω, asymmetricPowerLoss 1 τ (Y ω - lpQuantile 1 τ Y P) ∂P <
      ∫ ω, asymmetricPowerLoss 1 τ (Y ω - m) ∂P := by
  have := isProb_map hY
  simpa only [← lpQuantile_def, integral_asymmetricPowerLoss_sub_map hY] using
    expected_asymmetricPowerLoss_one_lt_of_ne_measure hτ (P.map Y) hcont hmono
      ((integrable_map_measure aestronglyMeasurable_id hY).mpr hint) hm

/-- Global score minimization at `p = 1` over `ℝ` for `τ ∈ (0, 1)` and an integrable
a.e.-measurable `Y` with continuous and strictly increasing `cdf (P.map Y)`. -/
theorem isMinOn_expected_asymmetricPowerLoss_one {Ω : Type*} [MeasurableSpace Ω] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hcont : Continuous (cdf (P.map Y)))
    (hmono : StrictMono (cdf (P.map Y))) (hint : Integrable Y P) :
    IsMinOn (fun m : ℝ ↦ ∫ ω, asymmetricPowerLoss 1 τ (Y ω - m) ∂P) Set.univ
      (lpQuantile 1 τ Y P) := fun m _ ↦
  (eq_or_ne m _).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
    (expected_asymmetricPowerLoss_one_lt_of_ne hτ Y P hY hcont hmono hint hne).le

/-! ### Median and mean specializations at $\tau = 1/2$ -/

/-- Specialization at `p = 1` and `τ = 1 / 2`: `lpQuantile 1 (1 / 2) Y P` recovers the median
`(P.map Y).quantile (1 / 2)` for any a.e.-measurable `Y` on a probability space. -/
theorem lpQuantile_one_half {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) :
    lpQuantile 1 (1 / 2) Y P = (P.map Y).quantile (1 / 2) :=
  lpQuantile_one_eq_quantile (1 / 2) Y P hY

/-- Specialization at `p = 2` and `τ = 1 / 2` (measure form): for an integrable probability
measure `μ` on `ℝ`, `measureLpQuantile 2 (1 / 2) μ` equals the mean `∫ y, y ∂μ`. -/
theorem measureLpQuantile_two_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    measureLpQuantile 2 (1 / 2) μ = ∫ y, y ∂μ := by
  have hτ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hμ1 : Integrable (fun y : ℝ ↦ |y| ^ (2 - 1)) μ := by
    simpa only [Nat.reduceSub, pow_one, id_eq] using hμ.abs
  rw [measureLpQuantile_eq_iff_foc (by norm_num) hτ μ hμ1]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; simp only [Nat.reduceSub, pow_one]; congr 1
  set m := ∫ y, y ∂μ
  have hzero : ∫ y, ((y - m)⁺ - (y - m)⁻) ∂μ = 0 := by
    have heq : (fun y : ℝ ↦ (y - m)⁺ - (y - m)⁻) = fun y ↦ y - m :=
      funext fun y ↦ posPart_sub_negPart (y - m)
    rw [heq, integral_sub (show Integrable (fun y : ℝ ↦ y) μ from hμ) (integrable_const m),
      integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
  rw [integral_sub (by simpa only [Nat.reduceSub, pow_one] using integrable_posPart_sub_pow hμ1 m)
    (by simpa only [Nat.reduceSub, pow_one] using integrable_negPart_sub_pow hμ1 m)] at hzero
  linarith

/-- Specialization at `p = 2` and `τ = 1 / 2`: for an integrable a.e.-measurable random variable
`Y` on a probability space, `lpQuantile 2 (1 / 2) Y P` equals the expectation `∫ ω, Y ω ∂P`. -/
theorem lpQuantile_two_half {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hint : Integrable Y P) :
    lpQuantile 2 (1 / 2) Y P = ∫ ω, Y ω ∂P := by
  have := isProb_map hY
  have hmap : ∫ y : ℝ, y ∂(P.map Y) = ∫ ω, Y ω ∂P := integral_map hY aestronglyMeasurable_id
  rw [lpQuantile_def, measureLpQuantile_two_half (P.map Y)
    ((integrable_map_measure aestronglyMeasurable_id hY).mpr hint), hmap]

/-! ### Law invariance, affine equivariance, monotonicity, and symmetry -/

/-- If `Y` has law `μ` under `P`, then `lpQuantile p τ Y P = measureLpQuantile p τ μ`. -/
theorem lpQuantile_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {μ : Measure ℝ}
    {P : Measure Ω} (hY : HasLaw Y μ P) (p : ℕ) (τ : ℝ) :
    lpQuantile p τ Y P = measureLpQuantile p τ μ := by rw [lpQuantile_def, hY.map_eq]

/-- Identically distributed random variables have equal `lpQuantile` at every `p : ℕ`, `τ : ℝ`. -/
theorem lpQuantile_eq_of_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω} {Q : Measure Ω'}
    (h : IdentDistrib X Y P Q) (p : ℕ) (τ : ℝ) :
    lpQuantile p τ X P = lpQuantile p τ Y Q := by rw [lpQuantile_def, lpQuantile_def, h.map_eq]

private lemma map_affine_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (a b : ℝ) :
    P.map (fun ω ↦ a + b * Y ω) = (P.map Y).map (fun x ↦ a + b * x) :=
  (AEMeasurable.map_map_of_aemeasurable
    (by fun_prop : Measurable (fun x : ℝ ↦ a + b * x)).aemeasurable hY).symm

private lemma map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) :
    P.map (fun ω ↦ -Y ω) = (P.map Y).neg := by
  rw [Measure.neg_def]
  exact (AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hY).symm

/-- Positive affine equivariance of `measureLpQuantile 1 τ` for a probability measure `μ` on
`ℝ`, `τ ∈ (0, 1)`, `a : ℝ`, and `0 < b`. -/
theorem measureLpQuantile_one_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    measureLpQuantile 1 τ (μ.map fun x ↦ a + b * x) = a + b * measureLpQuantile 1 τ μ := by
  have hprob : IsProbabilityMeasure (μ.map fun x ↦ a + b * x) := isProb_map (by fun_prop)
  rw [measureLpQuantile_one_eq_quantile, measureLpQuantile_one_eq_quantile]
  exact TauCeti.Probability.quantile_map_affine_pos hb hτ.1 hτ.2

/-- Positive affine equivariance of `lpQuantile 1 τ` for an a.e.-measurable `Y` on a probability
space, `τ ∈ (0, 1)`, `a : ℝ`, and `0 < b`. -/
theorem lpQuantile_one_affine {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    lpQuantile 1 τ (fun ω ↦ a + b * Y ω) P = a + b * lpQuantile 1 τ Y P := by
  have := isProb_map hY
  rw [lpQuantile_def, lpQuantile_def, map_affine_eq hY a b]
  exact measureLpQuantile_one_map_affine (P.map Y) hτ a hb

/-- Positive affine equivariance of `measureLpQuantile p τ` for `1 ≤ p`, `τ ∈ (0, 1)`, a
probability measure `μ` with finite `(p - 1)`-th absolute moment, `a : ℝ`, and `0 < b`. -/
theorem measureLpQuantile_map_affine {p : ℕ} (hp : 1 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    measureLpQuantile p τ (μ.map fun x ↦ a + b * x) = a + b * measureLpQuantile p τ μ := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · exact measureLpQuantile_one_map_affine μ hτ a hb
  · have haff_meas : Measurable (fun x : ℝ ↦ a + b * x) := by fun_prop
    have hprob : IsProbabilityMeasure (μ.map fun x ↦ a + b * x) := isProb_map haff_meas.aemeasurable
    have hμ_aff : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) (μ.map fun x ↦ a + b * x) := by
      rw [integrable_map_measure (by fun_prop) haff_meas.aemeasurable]
      have h1 : Integrable (fun x : ℝ ↦ (b * |x|) ^ (p - 1)) μ := by
        simp_rw [mul_pow]; exact hμ.const_mul _
      refine (((integrable_const (|a| ^ (p - 1))).add h1).const_mul
        ((2 : ℝ) ^ (p - 1))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_abs, Pi.add_apply]
      simpa only [abs_mul, abs_of_pos hb] using abs_add_pow_le (p - 1) a (b * x)
    set m₀ := measureLpQuantile p τ μ
    have hfoc : τ * (∫ y, (y - m₀)⁺ ^ (p - 1) ∂μ) =
        (1 - τ) * (∫ y, (y - m₀)⁻ ^ (p - 1) ∂μ) :=
      (measureLpQuantile_eq_iff_foc hp2 hτ μ hμ m₀).mp rfl
    rw [measureLpQuantile_eq_iff_foc hp2 hτ (μ.map fun x ↦ a + b * x) hμ_aff (a + b * m₀)]
    have hpos : ∫ z, (z - (a + b * m₀))⁺ ^ (p - 1) ∂(μ.map fun x ↦ a + b * x) =
        b ^ (p - 1) * ∫ x, (x - m₀)⁺ ^ (p - 1) ∂μ := by
      rw [integral_map haff_meas.aemeasurable
        (by simp_rw [posPart_def]; fun_prop : Continuous _).aestronglyMeasurable]
      simp_rw [show ∀ x : ℝ, (a + b * x - (a + b * m₀))⁺ ^ (p - 1) =
          b ^ (p - 1) * (x - m₀)⁺ ^ (p - 1) by
        intro x; rw [show a + b * x - (a + b * m₀) = b * (x - m₀) by ring,
          posPart_mul_of_nonneg hb.le, mul_pow]]
      rw [integral_const_mul]
    have hneg : ∫ z, (z - (a + b * m₀))⁻ ^ (p - 1) ∂(μ.map fun x ↦ a + b * x) =
        b ^ (p - 1) * ∫ x, (x - m₀)⁻ ^ (p - 1) ∂μ := by
      rw [integral_map haff_meas.aemeasurable
        (by simp_rw [negPart_def]; fun_prop : Continuous _).aestronglyMeasurable]
      simp_rw [show ∀ x : ℝ, (a + b * x - (a + b * m₀))⁻ ^ (p - 1) =
          b ^ (p - 1) * (x - m₀)⁻ ^ (p - 1) by
        intro x; rw [show a + b * x - (a + b * m₀) = b * (x - m₀) by ring,
          negPart_mul_of_nonneg hb.le, mul_pow]]
      rw [integral_const_mul]
    rw [hpos, hneg]
    linear_combination b ^ (p - 1) * hfoc

/-- Positive affine equivariance of `lpQuantile p τ` for `1 ≤ p`, `τ ∈ (0, 1)`, an
a.e.-measurable `Y` with integrable `|Y| ^ (p - 1)`, `a : ℝ`, and `0 < b`. -/
theorem lpQuantile_affine {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 1 ≤ p)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    lpQuantile p τ (fun ω ↦ a + b * Y ω) P = a + b * lpQuantile p τ Y P := by
  have := isProb_map hY
  rw [lpQuantile_def, lpQuantile_def, map_affine_eq hY a b]
  exact measureLpQuantile_map_affine hp hτ (P.map Y)
    ((integrable_abs_pow_map_iff hY _).mpr hint) a hb

/-- For `1 ≤ p` and a probability measure `μ` with finite `(p - 1)`-th absolute moment,
`τ ↦ measureLpQuantile p τ μ` is monotone on `(0, 1)`. -/
theorem monotoneOn_measureLpQuantile {p : ℕ} (hp : 1 ≤ p) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) :
    MonotoneOn (fun τ ↦ measureLpQuantile p τ μ) (Set.Ioo 0 1) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hτ
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp_rw [measureLpQuantile_one_eq_quantile]; exact Measure.monotoneOn_quantile μ hτ₁ hτ₂ hτ
  · have hk : 1 ≤ p - 1 := by omega
    set m₁ := measureLpQuantile p τ₁ μ; set m₂ := measureLpQuantile p τ₂ μ
    have hfoc₁ : τ₁ * (∫ y, (y - m₁)⁺ ^ (p - 1) ∂μ) =
        (1 - τ₁) * (∫ y, (y - m₁)⁻ ^ (p - 1) ∂μ) :=
      (measureLpQuantile_eq_iff_foc hp2 hτ₁ μ hμ m₁).mp rfl
    have hfoc₂ : focDiff (p - 1) τ₂ μ m₂ = 0 :=
      sub_eq_zero.mpr ((measureLpQuantile_eq_iff_foc hp2 hτ₂ μ hμ m₂).mp rfl)
    have hposA : 0 ≤ ∫ y, (y - m₁)⁺ ^ (p - 1) ∂μ :=
      integral_nonneg fun y ↦ pow_nonneg (posPart_nonneg _) _
    have hposB : 0 ≤ ∫ y, (y - m₁)⁻ ^ (p - 1) ∂μ :=
      integral_nonneg fun y ↦ pow_nonneg (negPart_nonneg _) _
    have hge : 0 ≤ focDiff (p - 1) τ₂ μ m₁ := by rw [focDiff]; nlinarith
    by_contra hlt; have := strictAnti_focDiff hk hτ₂ hμ (lt_of_not_ge hlt); linarith

/-- For `1 ≤ p` and an a.e.-measurable `Y` with integrable `|Y| ^ (p - 1)`,
`τ ↦ lpQuantile p τ Y P` is monotone on `(0, 1)`. -/
theorem monotoneOn_lpQuantile {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 1 ≤ p)
    (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P) :
    MonotoneOn (fun τ ↦ lpQuantile p τ Y P) (Set.Ioo 0 1) := by
  have := isProb_map hY
  simpa only [lpQuantile_def] using monotoneOn_measureLpQuantile hp (P.map Y)
    ((integrable_abs_pow_map_iff hY _).mpr hint)

/-- For `1 ≤ p`, a probability measure `μ` with continuous `cdf μ` and finite `(p - 1)`-th
absolute moment, `τ ↦ measureLpQuantile p τ μ` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_measureLpQuantile {p : ℕ} (hp : 1 ≤ p) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) :
    StrictMonoOn (fun τ ↦ measureLpQuantile p τ μ) (Set.Ioo 0 1) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hτ
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp_rw [measureLpQuantile_one_eq_quantile]
    exact Measure.strictMonoOn_quantile μ hcont hτ₁ hτ₂ hτ
  · have hk : 1 ≤ p - 1 := by omega
    set m₁ := measureLpQuantile p τ₁ μ; set m₂ := measureLpQuantile p τ₂ μ
    have hfoc₁ : τ₁ * (∫ y, (y - m₁)⁺ ^ (p - 1) ∂μ) =
        (1 - τ₁) * (∫ y, (y - m₁)⁻ ^ (p - 1) ∂μ) :=
      (measureLpQuantile_eq_iff_foc hp2 hτ₁ μ hμ m₁).mp rfl
    have hfoc₂ : focDiff (p - 1) τ₂ μ m₂ = 0 :=
      sub_eq_zero.mpr ((measureLpQuantile_eq_iff_foc hp2 hτ₂ μ hμ m₂).mp rfl)
    have hsing : μ {m₁} = 0 := (Measure.continuousAt_cdf_iff μ m₁).mp hcont.continuousAt
    have hsum_pos : 0 < ∫ y, ((y - m₁)⁺ ^ (p - 1) + (y - m₁)⁻ ^ (p - 1)) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg
        (fun y ↦ add_nonneg (pow_nonneg (posPart_nonneg _) _) (pow_nonneg (negPart_nonneg _) _))
        ((integrable_posPart_sub_pow hμ m₁).add (integrable_negPart_sub_pow hμ m₁))]
      have hsupp : Function.support
          (fun y : ℝ ↦ (y - m₁)⁺ ^ (p - 1) + (y - m₁)⁻ ^ (p - 1)) = {m₁}ᶜ := by
        ext y; simp only [Function.mem_support, ne_eq, mem_compl_iff, mem_singleton_iff]
        refine ⟨fun h heq ↦ by subst heq; simp [show p - 1 ≠ 0 by omega] at h, fun hne ↦ ?_⟩
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
        · exact (add_pos_of_nonneg_of_pos (pow_nonneg (posPart_nonneg _) _)
            (pow_pos (negPart_pos hlt) _)).ne'
        · exact (add_pos_of_pos_of_nonneg (pow_pos (posPart_pos hgt) _)
            (pow_nonneg (negPart_nonneg _) _)).ne'
      rw [hsupp, measure_compl (measurableSet_singleton m₁) (measure_ne_top μ _), hsing, tsub_zero,
        measure_univ]; exact one_pos
    rw [integral_add (integrable_posPart_sub_pow hμ m₁) (integrable_negPart_sub_pow hμ m₁)]
      at hsum_pos
    have hgt : 0 < focDiff (p - 1) τ₂ μ m₁ := by rw [focDiff]; nlinarith [hτ₁.1, sub_pos.mpr hτ₁.2]
    by_contra hle; have := (strictAnti_focDiff hk hτ₂ hμ).antitone (le_of_not_gt hle); linarith

/-- For `1 ≤ p`, an a.e.-measurable `Y` with continuous `cdf (P.map Y)` and integrable
`|Y| ^ (p - 1)`, `τ ↦ lpQuantile p τ Y P` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_lpQuantile {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 1 ≤ p)
    (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    (hcont : Continuous (cdf (P.map Y))) (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P) :
    StrictMonoOn (fun τ ↦ lpQuantile p τ Y P) (Set.Ioo 0 1) := by
  have := isProb_map hY
  simpa only [lpQuantile_def] using strictMonoOn_measureLpQuantile hp (P.map Y) hcont
    ((integrable_abs_pow_map_iff hY _).mpr hint)

/-- Reflection identity `measureLpQuantile p τ μ.neg = -measureLpQuantile p (1 - τ) μ` for
`2 ≤ p`, `τ ∈ (0, 1)`, and a probability measure `μ` with finite `(p - 1)`-th absolute moment. -/
theorem measureLpQuantile_neg_of_two_le {p : ℕ} (hp : 2 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) :
    measureLpQuantile p τ μ.neg = -measureLpQuantile p (1 - τ) μ := by
  have hprob_neg := isProbabilityMeasure_neg μ
  have h1τ : 1 - τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hτ.2, by linarith [hτ.1]⟩
  set m₀ := measureLpQuantile p (1 - τ) μ
  have hfoc : (1 - τ) * (∫ y, (y - m₀)⁺ ^ (p - 1) ∂μ) =
      (1 - (1 - τ)) * (∫ y, (y - m₀)⁻ ^ (p - 1) ∂μ) :=
    (measureLpQuantile_eq_iff_foc hp h1τ μ hμ m₀).mp rfl
  rw [measureLpQuantile_eq_iff_foc hp hτ μ.neg (integrable_abs_pow_neg hμ) (-m₀),
    integral_posPart_sub_pow_neg, integral_negPart_sub_pow_neg, neg_neg]
  linarith

/-- Reflection identity `lpQuantile p τ (-Y) P = -lpQuantile p (1 - τ) Y P` for `2 ≤ p`,
`τ ∈ (0, 1)`, and an a.e.-measurable `Y` with integrable `|Y| ^ (p - 1)`. -/
theorem lpQuantile_neg_of_two_le {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 2 ≤ p)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P) :
    lpQuantile p τ (fun ω ↦ -Y ω) P = -lpQuantile p (1 - τ) Y P := by
  have := isProb_map hY
  rw [lpQuantile_def, lpQuantile_def, map_neg_eq hY]
  exact measureLpQuantile_neg_of_two_le hp hτ (P.map Y)
    ((integrable_abs_pow_map_iff hY _).mpr hint)

/-- Reflection identity `measureLpQuantile p τ μ.neg = -measureLpQuantile p (1 - τ) μ` for
`1 ≤ p`, `τ ∈ (0, 1)`, continuous `cdf μ` strictly increasing on `cdf μ ⁻¹' (0, 1)`, and
finite `(p - 1)`-th absolute moment. -/
theorem measureLpQuantile_neg {p : ℕ} (hp : 1 ≤ p) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) :
    measureLpQuantile p τ μ.neg = -measureLpQuantile p (1 - τ) μ := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have hprob_neg := isProbabilityMeasure_neg μ
    have hmap : μ.neg = μ.map fun x ↦ 0 + -1 * x := by rw [Measure.neg_def]; congr 1; ext x; ring
    rw [measureLpQuantile_one_eq_quantile, measureLpQuantile_one_eq_quantile, hmap,
      TauCeti.Probability.quantile_map_affine_neg (by norm_num : (-1 : ℝ) < 0) hτ.1 hτ.2]
    have h1τ : 1 - τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hτ.2, by linarith [hτ.1]⟩
    rw [Measure.upperQuantile_eq_of_cdf_eq μ hmono (Measure.cdf_quantile μ hcont h1τ.1 h1τ.2) h1τ]
    ring
  · exact measureLpQuantile_neg_of_two_le hp2 hτ μ hμ

/-- Reflection identity `lpQuantile p τ (-Y) P = -lpQuantile p (1 - τ) Y P` for `1 ≤ p`,
`τ ∈ (0, 1)`, continuous `cdf (P.map Y)` strictly increasing on `cdf (P.map Y) ⁻¹' (0, 1)`, and
integrable `|Y| ^ (p - 1)`. -/
theorem lpQuantile_neg {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 1 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hcont : Continuous (cdf (P.map Y)))
    (hmono : StrictMonoOn (cdf (P.map Y)) (cdf (P.map Y) ⁻¹' Set.Ioo 0 1))
    (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P) :
    lpQuantile p τ (fun ω ↦ -Y ω) P = -lpQuantile p (1 - τ) Y P := by
  have := isProb_map hY
  rw [lpQuantile_def, lpQuantile_def, map_neg_eq hY]
  exact measureLpQuantile_neg hp hτ (P.map Y) hcont hmono
    ((integrable_abs_pow_map_iff hY _).mpr hint)

/-- Symmetry under `μ.IsNegInvariant` for `2 ≤ p`, `τ ∈ (0, 1)`, and integrable `|y| ^ (p - 1)`:
`measureLpQuantile p (1 - τ) μ = -measureLpQuantile p τ μ`. -/
theorem measureLpQuantile_one_sub_of_isNegInvariant_of_two_le {p : ℕ} (hp : 2 ≤ p)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) :
    measureLpQuantile p (1 - τ) μ = -measureLpQuantile p τ μ := by
  have h := measureLpQuantile_neg_of_two_le hp ⟨sub_pos.mpr hτ.2, by linarith [hτ.1]⟩ μ hμ
  rwa [Measure.neg_eq_self, sub_sub_cancel] at h

/-- Center vanishing `measureLpQuantile p (1 / 2) μ = 0` under `μ.IsNegInvariant` for `2 ≤ p`
and integrable `|y| ^ (p - 1)`. -/
theorem measureLpQuantile_half_of_isNegInvariant_of_two_le {p : ℕ} (hp : 2 ≤ p)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) :
    measureLpQuantile p (1 / 2) μ = 0 := by
  have h := measureLpQuantile_one_sub_of_isNegInvariant_of_two_le hp (τ := 1 / 2) (by norm_num) μ hμ
  norm_num at h; linarith

/-- Symmetry under `μ.IsNegInvariant` for `1 ≤ p`, `τ ∈ (0, 1)`, continuous `cdf μ` strictly
increasing on `cdf μ ⁻¹' (0, 1)`, and integrable `|y| ^ (p - 1)`. -/
theorem measureLpQuantile_one_sub_of_isNegInvariant {p : ℕ} (hp : 1 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (hcont : Continuous (cdf μ)) (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) :
    measureLpQuantile p (1 - τ) μ = -measureLpQuantile p τ μ := by
  have h := measureLpQuantile_neg hp ⟨sub_pos.mpr hτ.2, by linarith [hτ.1]⟩ μ hcont hmono hμ
  rwa [Measure.neg_eq_self, sub_sub_cancel] at h

/-- Center vanishing `measureLpQuantile p (1 / 2) μ = 0` under `μ.IsNegInvariant` for `1 ≤ p`,
continuous `cdf μ` strictly increasing on `cdf μ ⁻¹' (0, 1)`, and integrable `|y| ^ (p - 1)`. -/
theorem measureLpQuantile_half_of_isNegInvariant {p : ℕ} (hp : 1 ≤ p) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (p - 1)) μ) :
    measureLpQuantile p (1 / 2) μ = 0 := by
  have h := measureLpQuantile_one_sub_of_isNegInvariant hp (τ := 1 / 2) (by norm_num) μ hcont
    hmono hμ
  norm_num at h; linarith

/-- Symmetry under `(P.map Y).IsNegInvariant` for `2 ≤ p`, `τ ∈ (0, 1)`, and integrable
`|Y| ^ (p - 1)`: `lpQuantile p (1 - τ) Y P = -lpQuantile p τ Y P`. -/
theorem lpQuantile_one_sub_of_isNegInvariant_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (hp : 2 ≤ p) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) [(P.map Y).IsNegInvariant]
    (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P) :
    lpQuantile p (1 - τ) Y P = -lpQuantile p τ Y P := by
  have := isProb_map hY
  exact measureLpQuantile_one_sub_of_isNegInvariant_of_two_le hp hτ (P.map Y)
    ((integrable_abs_pow_map_iff hY _).mpr hint)

/-- Center vanishing `lpQuantile p (1 / 2) Y P = 0` under `(P.map Y).IsNegInvariant` for
`2 ≤ p` and integrable `|Y| ^ (p - 1)`. -/
theorem lpQuantile_half_of_isNegInvariant_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (hp : 2 ≤ p) (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) [(P.map Y).IsNegInvariant]
    (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P) :
    lpQuantile p (1 / 2) Y P = 0 := by
  have h := lpQuantile_one_sub_of_isNegInvariant_of_two_le hp (τ := 1 / 2) (by norm_num) Y P hY
    hint
  norm_num at h; linarith

/-- Symmetry under `(P.map Y).IsNegInvariant` for `1 ≤ p`, `τ ∈ (0, 1)`, continuous
`cdf (P.map Y)` strictly increasing on `cdf (P.map Y) ⁻¹' (0, 1)`, and integrable
`|Y| ^ (p - 1)`. -/
theorem lpQuantile_one_sub_of_isNegInvariant {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (hp : 1 ≤ p) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (Y : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) [(P.map Y).IsNegInvariant]
    (hcont : Continuous (cdf (P.map Y)))
    (hmono : StrictMonoOn (cdf (P.map Y)) (cdf (P.map Y) ⁻¹' Set.Ioo 0 1))
    (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P) :
    lpQuantile p (1 - τ) Y P = -lpQuantile p τ Y P := by
  have := isProb_map hY
  exact measureLpQuantile_one_sub_of_isNegInvariant hp hτ (P.map Y) hcont hmono
    ((integrable_abs_pow_map_iff hY _).mpr hint)

/-- Center vanishing `lpQuantile p (1 / 2) Y P = 0` under `(P.map Y).IsNegInvariant` for
`1 ≤ p`, continuous `cdf (P.map Y)` strictly increasing on `cdf (P.map Y) ⁻¹' (0, 1)`, and
integrable `|Y| ^ (p - 1)`. -/
theorem lpQuantile_half_of_isNegInvariant {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (hp : 1 ≤ p) (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) [(P.map Y).IsNegInvariant]
    (hcont : Continuous (cdf (P.map Y)))
    (hmono : StrictMonoOn (cdf (P.map Y)) (cdf (P.map Y) ⁻¹' Set.Ioo 0 1))
    (hint : Integrable (fun ω ↦ |Y ω| ^ (p - 1)) P) :
    lpQuantile p (1 / 2) Y P = 0 := by
  have h := lpQuantile_one_sub_of_isNegInvariant hp (τ := 1 / 2) (by norm_num) Y P hY hcont hmono
    hint
  norm_num at h; linarith

end Papers.arxiv_2209_12855

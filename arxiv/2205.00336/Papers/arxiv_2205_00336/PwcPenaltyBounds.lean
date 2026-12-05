module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00336.Defs
public import Papers.arxiv_2205_00336.ExtendedStein
public import Papers.arxiv_2205_00336.UnitRademacher

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2205_00336.ConcentrationAndRademacher
import Papers.arxiv_2205_00336.MaximalAndMoments
import Papers.arxiv_2205_00336.OracleAndRisk
import Papers.arxiv_2205_00336.RationalStepApprox
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Penalty Bounds and Gaussian KDE Convolution for Biased Risk Minimization

Formalizes structural and random penalty estimation bounds (`\ref{thrm-pwc-rate}` /
`\ref{corollary-pwc-rate}` in `supplement.tex:783-873`), Gaussian convolution and Fubini IBP
identities for `stieltjesPenalty`, and TV inheritance in `classGnh` for `arXiv:2205.00336` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_00336.integral_abs_sub_phiSigma_score_le`,
  `Papers.arxiv_2205_00336.structural_penalty_err_le`: repaired $L^1$ score and penalty bounds.
- `Papers.arxiv_2205_00336.integral_phiSigma_gaussianReal`,
  `Papers.arxiv_2205_00336.stieltjesPenalty_eq_neg_integral_deriv_of_phiSigma_comb`,
  `Papers.arxiv_2205_00336.stieltjesPenalty_mixtureDensity_eq_integral`: KDE convolution & Fubini.
- `Papers.arxiv_2205_00336.eVariationOn_stieltjesPenalty_phiSigma_le`,
  `Papers.arxiv_2205_00336.integrable_sup_classC0_penalty_err`,
  `Papers.arxiv_2205_00336.integral_sup_classC0_penalty_err_le`: $\mathcal{G}_{n,h}$ TV and
  $\mathcal{C}_{0,n}$ random penalty bounds.
- `Papers.arxiv_2205_00336.halfUnitBVClass`: scaled $1/2$-bounded, TV-$\le 1$ BV class and
  helpers exported for measurable ERM selection.

## Source correspondence & errata

Corresponds to `supplement.tex` (Appendix B, lines 783–873).
Errata: none (note `integral_abs_sub_phiSigma_score_le` supplies the repaired triangle-inequality
bound `(5 / √(2 * π)) * h^2 / σ^3` replacing the unsigned equality in `supplement.tex:794`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

private lemma fin_univ_nonempty' {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Average of `n` coordinates bounded pointwise by `C` is at most `C` in absolute value. -/
theorem abs_inv_nat_sum_le {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} {C : ℝ}
    (hf : ∀ i, |f i| ≤ C) : |(n : ℝ)⁻¹ * ∑ i : Fin n, f i| ≤ C := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ hf i)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']

private lemma boundedVariationOn_abs_bound' {d : ℝ → ℝ} (hd : BoundedVariationOn d univ) :
    ∃ C : ℝ, ∀ x : ℝ, |d x| ≤ C :=
  ⟨|d 0| + (eVariationOn d univ).toReal, fun x ↦ by
    have hdist := hd.dist_le (mem_univ x) (mem_univ 0)
    rw [Real.dist_eq] at hdist; linarith [abs_sub_abs_le_abs_sub (d x) (d 0)]⟩

private lemma integrable_vectorMeasure_of_bound' {φ d : ℝ → ℝ} (hd : BoundedVariationOn d univ)
    (hφ_meas : AEStronglyMeasurable φ hd.vectorMeasure.variation) {M : ℝ}
    (hφ_bd : ∀ t, |φ t| ≤ M) : hd.vectorMeasure.Integrable φ :=
  Integrable.of_bound hφ_meas M (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using hφ_bd t)

/-! ### 1. Structural $L^1$ Score-Difference Bound -/

section StructuralPenaltyError

private lemma integrableOn_Ioi_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * a ^ 2))) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * a ^ 2)) = a ^ 2 := by
  let g : ℝ → ℝ := fun y ↦ -a ^ 2 * Real.exp (-y ^ 2 / (2 * a ^ 2))
  have hg : ∀ y ∈ Ici (0 : ℝ), HasDerivAt g (y * Real.exp (-y ^ 2 / (2 * a ^ 2))) y := fun y _ ↦ by
    have hq : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * a ^ 2)) (-y / a ^ 2) y := by
      convert ((hasDerivAt_pow 2 y).neg.div_const (2 * a ^ 2)) using 1; field_simp [ha.ne']; ring
    convert hq.exp.const_mul (-a ^ 2) using 1; field_simp [ha.ne']
  have hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ y * Real.exp (-y ^ 2 / (2 * a ^ 2)) :=
    fun y hy ↦ mul_nonneg (mem_Ioi.mp hy).le (Real.exp_pos _).le
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop two_ne_zero)).atBot_div_const (by positivity))).const_mul (-a ^ 2)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hg hnn hlim, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg hnn hlim]; simp [g]⟩

private lemma integrable_and_integral_abs_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ |y| * Real.exp (-y ^ 2 / (2 * a ^ 2))) volume ∧
      ∫ y : ℝ, |y| * Real.exp (-y ^ 2 / (2 * a ^ 2)) = 2 * a ^ 2 := by
  let f : ℝ → ℝ := fun y ↦ |y| * Real.exp (-y ^ 2 / (2 * a ^ 2))
  obtain ⟨hIoi0, hIoi0_val⟩ := integrableOn_Ioi_mul_exp_neg_sq ha
  have hIoi : IntegrableOn f (Ioi 0) volume := hIoi0.congr_fun
    (fun y hy ↦ by dsimp [f]; rw [abs_of_pos (mem_Ioi.mp hy)]) measurableSet_Ioi
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio 0 = Ioi 0 := by ext y; simp
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hIic : IntegrableOn f (Iic 0) volume :=
    (show Iic (0 : ℝ) = Iio 0 ∪ {0} by ext y; simp [le_iff_lt_or_eq]) ▸
      ((hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp
        (hpre ▸ hIoi.congr_fun (fun y _ ↦ by simp [f]) measurableSet_Ioi)).union
        (integrableOn_singleton (hx := by simp))
  have hval : ∫ y in Ioi (0 : ℝ), f y = a ^ 2 := (setIntegral_congr_fun measurableSet_Ioi
    fun y hy ↦ by dsimp [f]; rw [abs_of_pos (mem_Ioi.mp hy)]).trans hIoi0_val
  have hu := setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi
  refine ⟨integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ hIic.union hIoi), ?_⟩
  rw [Iic_union_Ioi, setIntegral_univ, integral_Iic_eq_integral_Iio,
    ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (Iio 0), hpre,
    show (fun x ↦ f (-x)) = f from funext fun x ↦ by simp [f], hval] at hu; linarith

private lemma integrable_score_phiSigma {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ y / a ^ 2 * phiSigma a y) volume :=
  ((integrable_and_integral_abs_mul_exp_neg_sq ha).1.const_mul
    ((a ^ 2 * √(2 * π * a ^ 2))⁻¹)).mono'
    ((measurable_id.div_const _).mul (measurable_phiSigma a)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, phiSigma_eq, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos ha), abs_mul,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))), abs_of_pos (Real.exp_pos _)]
      exact le_of_eq (by ring))

/-- Repaired $L^1$ Gaussian score-difference bound (`supplement.tex:783-799`):
for `0 < σ`, `0 < h`, and `v = √(σ ^ 2 + h ^ 2)`,
`∫ |y / σ^2 * φ_σ(y) - y / v^2 * φ_v(y)| dy ≤ (5 / √(2π)) * h^2 / σ^3`. -/
theorem integral_abs_sub_phiSigma_score_le {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) :
    ∫ y : ℝ, |y / σ ^ 2 * phiSigma σ y -
        y / (√(σ ^ 2 + h ^ 2)) ^ 2 * phiSigma √(σ ^ 2 + h ^ 2) y| ≤
      (5 / √(2 * π)) * h ^ 2 / σ ^ 3 := by
  let v := √(σ ^ 2 + h ^ 2); have hv_sq : v ^ 2 = σ ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hσ_lt_v : σ < v :=
    (sq_lt_sq₀ hσ.le hv_pos.le).mp (by rw [hv_sq]; linarith [sq_pos_of_pos hh])
  have hscore {a : ℝ} (ha : 0 < a) (y : ℝ) : y / a ^ 2 * phiSigma a y =
      (√(2 * π))⁻¹ * (a ^ 3)⁻¹ * (y * Real.exp (-y ^ 2 / (2 * a ^ 2))) := by
    rw [phiSigma_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le, mul_comm (√(2 * π)),
      mul_inv]
    field_simp [ha.ne']
  let Eσ (y : ℝ) := Real.exp (-y ^ 2 / (2 * σ ^ 2))
  let Ev (y : ℝ) := Real.exp (-y ^ 2 / (2 * v ^ 2))
  let c1 := (σ ^ 3)⁻¹ - (v ^ 3)⁻¹; let c2 := (v ^ 3)⁻¹
  have hE_le (y : ℝ) : Eσ y ≤ Ev y := Real.exp_le_exp.mpr
    (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg y, hv_sq])
  have hc1 : 0 ≤ c1 :=
    sub_nonneg.mpr (inv_anti₀ (pow_pos hσ 3) (pow_le_pow_left₀ hσ.le hσ_lt_v.le 3))
  have hpt (y : ℝ) : |y / σ ^ 2 * phiSigma σ y - y / v ^ 2 * phiSigma v y| ≤
      (√(2 * π))⁻¹ * (c1 * (|y| * Eσ y) + c2 * (|y| * Ev y - |y| * Eσ y)) := by
    rw [hscore hσ y, hscore hv_pos y,
      show (√(2 * π))⁻¹ * (σ ^ 3)⁻¹ * (y * Eσ y) - (√(2 * π))⁻¹ * (v ^ 3)⁻¹ * (y * Ev y) =
        (√(2 * π))⁻¹ * (c1 * (y * Eσ y) - c2 * (y * (Ev y - Eσ y))) by dsimp [c1, c2]; ring,
      abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq ?_) (by positivity)
    rw [abs_mul, abs_of_nonneg hc1, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hv_pos 3)), abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hE_le y))]
    ring
  obtain ⟨hIσ, hIσ_val⟩ := integrable_and_integral_abs_mul_exp_neg_sq hσ
  obtain ⟨hIv, hIv_val⟩ := integrable_and_integral_abs_mul_exp_neg_sq hv_pos
  have hint1 : Integrable (fun y ↦ c1 * (|y| * Eσ y)) volume := hIσ.const_mul c1
  have hint2 : Integrable (fun y ↦ c2 * (|y| * Ev y - |y| * Eσ y)) volume :=
    (hIv.sub hIσ).const_mul c2
  have h12 : Integrable (fun y ↦ c1 * (|y| * Eσ y) + c2 * (|y| * Ev y - |y| * Eσ y)) volume :=
    hint1.add hint2
  have hmono : ∫ y : ℝ, |y / σ ^ 2 * phiSigma σ y - y / v ^ 2 * phiSigma v y| ≤
      (√(2 * π))⁻¹ * (c1 * (2 * σ ^ 2) + c2 * (2 * v ^ 2 - 2 * σ ^ 2)) := by
    refine (integral_mono ((integrable_score_phiSigma hσ).sub
      (integrable_score_phiSigma hv_pos)).abs (h12.const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      hIσ_val, integral_sub hIv hIσ, hIv_val, hIσ_val]
  let t := σ / v
  have h1t_le : 1 - t ≤ h ^ 2 / (2 * σ ^ 2) := by
    rw [show 1 - t = h ^ 2 / (v * (v + σ)) by
      dsimp only [t]; field_simp [hv_pos.ne', (add_pos hv_pos hσ).ne']; nlinarith [hv_sq]]
    exact div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) (by nlinarith [hσ_lt_v])
  rw [show c1 * (2 * σ ^ 2) + c2 * (2 * v ^ 2 - 2 * σ ^ 2) =
      (2 / σ) * (1 - t) * (1 + 2 * t + 2 * t ^ 2) by
    dsimp only [t, c1, c2]; field_simp [hσ.ne', hv_pos.ne']; ring] at hmono
  have h1 : (2 / σ) * (1 - t) * (1 + 2 * t + 2 * t ^ 2) ≤ 5 * h ^ 2 / σ ^ 3 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left h1t_le (by positivity))
      (by have : t ≤ 1 := (div_le_one hv_pos).mpr hσ_lt_v.le
          nlinarith [sq_nonneg t, div_nonneg hσ.le hv_pos.le] : 1 + 2 * t + 2 * t ^ 2 ≤ 5)
      (by positivity) (by positivity)).trans_eq (by field_simp [hσ.ne'])
  exact hmono.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))

private lemma stieltjesPenalty_mixtureDensity_eq_avg {a : ℝ} (ha : 0 < a) {n : ℕ} (θ : Fin n → ℝ)
    {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    stieltjesPenalty (mixtureDensity a θ) d =
      (n : ℝ)⁻¹ * ∑ i : Fin n, stieltjesPenalty (fun t ↦ phiSigma a (t - θ i)) d := by
  rw [stieltjesPenalty_of_boundedVariationOn _ hd,
    show mixtureDensity a θ = fun t ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, phiSigma a (t - θ i) from
      funext fun t ↦ by rw [mixtureDensity_apply, smul_eq_mul],
    VectorMeasure.integral_fun_smul, smul_eq_mul,
    VectorMeasure.integral_finsetSum Finset.univ (f := fun i t ↦ phiSigma a (t - θ i))
      (fun i _ ↦ integrable_vectorMeasure_of_bound' hd
        ((continuous_phiSigma a).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (fun t ↦ by rw [abs_of_nonneg (phiSigma_nonneg _ _)]; exact phiSigma_le_inv_sqrt ha _))]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (stieltjesPenalty_of_boundedVariationOn _ hd).symm

private lemma stieltjesPenalty_phiSigma_eq_integral_shift (μ : ℝ) {a : ℝ} (ha : 0 < a)
    {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    stieltjesPenalty (fun t ↦ phiSigma a (t - μ)) d =
      ∫ y : ℝ, (y / a ^ 2 * phiSigma a y) * d (y + μ) := by
  rw [show stieltjesPenalty (fun t ↦ phiSigma a (t - μ)) d =
      (a ^ 2)⁻¹ * ∫ t, (t - μ) * d t ∂gaussianReal μ (sigmaSq a) by
        rw [extended_stein_lemma_gaussianReal μ ha hd, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero 2 ha.ne'), one_mul],
    integral_gaussianReal_eq_integral_smul (sigmaSq_ne_zero_iff.mpr ha.ne'), ← integral_const_mul,
    show ∫ t : ℝ, (a ^ 2)⁻¹ * (gaussianPDFReal μ (sigmaSq a) t • ((t - μ) * d t)) =
      ∫ t : ℝ, ((t - μ) / a ^ 2 * phiSigma a (t - μ)) * d t from integral_congr_ae (ae_of_all _
        fun t ↦ by simp only [smul_eq_mul, show gaussianPDFReal μ (sigmaSq a) t = phiSigma a (t - μ)
          by rw [phiSigma_eq, gaussianPDFReal_def, coe_sigmaSq]]; ring),
    ← integral_add_right_eq_self (fun t ↦ ((t - μ) / a ^ 2 * phiSigma a (t - μ)) * d t) μ]
  simp only [add_sub_cancel_right]

/-- Structural penalty estimation error bound (`supplement.tex:783-799`, repaired):
comparing `mixtureDensity σ θ` and `mixtureDensity √(σ^2 + h^2) θ` against any bounded BV `d`. -/
theorem structural_penalty_err_le {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) {d : ℝ → ℝ} {M : ℝ} (hd_bd : ∀ t, |d t| ≤ M)
    (hd_bv : BoundedVariationOn d Set.univ) :
    |stieltjesPenalty (mixtureDensity σ θ) d -
        stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d| ≤
      M * (5 / √(2 * π)) * h ^ 2 / σ ^ 3 := by
  let v := √(σ ^ 2 + h ^ 2); have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hint_shift {a : ℝ} (ha : 0 < a) (i : Fin n) :
      Integrable (fun y : ℝ ↦ (y / a ^ 2 * phiSigma a y) * d (y + θ i)) volume :=
    ((integrable_score_phiSigma ha).abs.const_mul M).mono'
      (((continuous_id.div_const _).mul (continuous_phiSigma a)).measurable.mul
        ((measurable_of_boundedVariationOn hd_bv).comp
          (measurable_id.add_const _))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hd_bd _) (abs_nonneg _))
  rw [stieltjesPenalty_mixtureDensity_eq_avg hσ θ hd_bv,
    stieltjesPenalty_mixtureDensity_eq_avg hv_pos θ hd_bv, ← mul_sub, ← Finset.sum_sub_distrib]
  refine abs_inv_nat_sum_le hn fun i ↦ ?_
  rw [stieltjesPenalty_phiSigma_eq_integral_shift (θ i) hσ hd_bv,
    stieltjesPenalty_phiSigma_eq_integral_shift (θ i) hv_pos hd_bv,
    ← integral_sub (hint_shift hσ i) (hint_shift hv_pos i)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((hint_shift hσ i).sub
    (hint_shift hv_pos i)).abs (((integrable_score_phiSigma hσ).sub
    (integrable_score_phiSigma hv_pos)).abs.mul_const M) fun y ↦ by
      simp only [Pi.sub_apply, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hd_bd _) (abs_nonneg _)).trans ?_)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (integral_abs_sub_phiSigma_score_le hσ hh)
    ((abs_nonneg (d 0)).trans (hd_bd 0))).trans_eq (by ring)

end StructuralPenaltyError

/-! ### 2. Gaussian KDE Convolution and IBP Fubini Identities -/

section ConvolutionAndFubini

private lemma gaussianPDFReal_mul_phiSigma_eq {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) (θ t y : ℝ) :
    let v2 := σ ^ 2 + h ^ 2; let m := (h ^ 2 * θ + σ ^ 2 * t) / v2
    let s : ℝ≥0 := ⟨σ ^ 2 * h ^ 2 / v2, by positivity⟩
    gaussianPDFReal θ (sigmaSq σ) y * phiSigma h (t - y) =
      phiSigma √v2 (t - θ) * gaussianPDFReal m s y := by
  intro v2 m s; have hv2_pos : 0 < v2 := by positivity
  have hs_coe : (s : ℝ) = σ ^ 2 * h ^ 2 / v2 := rfl
  have hrt {a : ℝ} (ha : 0 < a) : √(2 * π * a ^ 2) = a * √(2 * π) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le, mul_comm]
  have hpref : (√(2 * π * σ ^ 2))⁻¹ * (√(2 * π * h ^ 2))⁻¹ =
      (√(2 * π * (√v2) ^ 2))⁻¹ * (√(2 * π * (s : ℝ)))⁻¹ := by
    rw [Real.sq_sqrt hv2_pos.le, ← mul_inv, ← mul_inv]; congr 1
    calc √(2 * π * σ ^ 2) * √(2 * π * h ^ 2)
        = (√(2 * π)) ^ 2 * (σ * h) := by rw [hrt hσ, hrt hh]; ring
      _ = 2 * π * (σ * h) := by rw [Real.sq_sqrt (by positivity)]
      _ = √((2 * π * v2) * (2 * π * (s : ℝ))) := (Real.sqrt_sq (by positivity)).symm.trans (by
          congr 1; rw [hs_coe]; dsimp only [v2]; field_simp [hv2_pos.ne'])
      _ = √(2 * π * v2) * √(2 * π * (s : ℝ)) := Real.sqrt_mul (by positivity) _
  rw [gaussianPDFReal_def, phiSigma_eq, phiSigma_eq, gaussianPDFReal_def, coe_sigmaSq,
    mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add, hpref]
  congr 2; rw [Real.sq_sqrt hv2_pos.le, hs_coe]; dsimp only [m, v2]
  field_simp [hσ.ne', hh.ne', hv2_pos.ne']; ring

/-- Gaussian KDE convolution identity:
`∫ y, φ_h(t - y) ∂N(θ, σ^2) = φ_{√(σ^2 + h^2)}(t - θ)`. -/
theorem integral_phiSigma_gaussianReal {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) (θ t : ℝ) :
    ∫ y : ℝ, phiSigma h (t - y) ∂gaussianReal θ (sigmaSq σ) =
      phiSigma √(σ ^ 2 + h ^ 2) (t - θ) := by
  let s : ℝ≥0 := ⟨σ ^ 2 * h ^ 2 / (σ ^ 2 + h ^ 2), by positivity⟩
  have hs_ne : s ≠ 0 := by
    rw [← NNReal.coe_ne_zero]; exact (div_pos (by positivity) (by positivity)).ne'
  rw [integral_gaussianReal_eq_integral_smul (sigmaSq_ne_zero_iff.mpr hσ.ne')]
  simp_rw [smul_eq_mul, gaussianPDFReal_mul_phiSigma_eq hσ hh θ t]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hs_ne, mul_one]

private lemma deriv_phiSigma_shift_apply (a μ t : ℝ) :
    deriv (fun u ↦ phiSigma a (u - μ)) t = -(t - μ) / a ^ 2 * phiSigma a (t - μ) := by
  simpa [Function.comp_def, mul_one] using
    ((hasDerivAt_phiSigma a (t - μ)).comp t ((hasDerivAt_id t).sub_const μ)).deriv

/-- Integrability of the derivative of a shifted Gaussian density `phiSigma a (· - μ)` on `ℝ`. -/
theorem integrable_deriv_phiSigma_shift' (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (deriv (fun u ↦ phiSigma a (u - μ))) volume := by
  rw [show deriv (fun u ↦ phiSigma a (u - μ)) = fun t ↦ -((t - μ) / a ^ 2 * phiSigma a (t - μ))
    from funext fun t ↦ (deriv_phiSigma_shift_apply a μ t).trans (by ring)]
  exact ((integrable_score_phiSigma ha).comp_sub_right μ).neg

/-- Linearity of the pointwise derivative for finite sums of shifted Gaussian densities. -/
theorem deriv_phiSigma_comb {ι : Type*} (I : Finset ι) (c m s : ι → ℝ) (t : ℝ) :
    deriv (fun u ↦ ∑ k ∈ I, c k * phiSigma (s k) (u - m k)) t =
      ∑ k ∈ I, c k * deriv (fun u ↦ phiSigma (s k) (u - m k)) t :=
  (HasDerivAt.fun_sum fun k _ ↦ by
    simpa [Function.comp_def, mul_one, deriv_phiSigma_shift_apply] using
      (((hasDerivAt_phiSigma (s k) (t - m k)).comp t
        ((hasDerivAt_id t).sub_const (m k))).const_mul (c k))).deriv

private lemma stieltjesPenalty_phiSigma_eq_neg_integral_deriv_aux {a : ℝ} (ha : 0 < a) (μ : ℝ)
    {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    stieltjesPenalty (fun t ↦ phiSigma a (t - μ)) d =
      -∫ t, d t * deriv (fun u ↦ phiSigma a (u - μ)) t := by
  rw [stieltjesPenalty_phiSigma_eq_integral_shift μ ha hd, ← integral_neg,
    ← integral_add_right_eq_self (fun t ↦ -(d t * deriv (fun u ↦ phiSigma a (u - μ)) t)) μ]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    dsimp only; rw [deriv_phiSigma_shift_apply]; simp only [add_sub_cancel_right]; ring)

/-- Integration-by-parts identity for `stieltjesPenalty` against any finite linear combination of
positive-scale Gaussian densities `∑ k ∈ I, c k * φ_{s k}(· - m k)`. -/
theorem stieltjesPenalty_eq_neg_integral_deriv_of_phiSigma_comb {ι : Type*} (I : Finset ι)
    (c m s : ι → ℝ) (hs : ∀ k ∈ I, 0 < s k) {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    stieltjesPenalty (fun t ↦ ∑ k ∈ I, c k * phiSigma (s k) (t - m k)) d =
      -∫ t, d t * deriv (fun u ↦ ∑ k ∈ I, c k * phiSigma (s k) (u - m k)) t := by
  classical
  obtain ⟨Cd, hCd⟩ := boundedVariationOn_abs_bound' hd
  have hvm_int : ∀ k ∈ I, hd.vectorMeasure.Integrable (fun t ↦ c k * phiSigma (s k) (t - m k)) :=
    fun k hk ↦ integrable_vectorMeasure_of_bound' hd (continuous_const.mul ((continuous_phiSigma
      (s k)).comp (continuous_id.sub continuous_const))).aestronglyMeasurable (fun t ↦ by
      rw [abs_mul, abs_of_nonneg (phiSigma_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (phiSigma_le_inv_sqrt (hs k hk) _) (abs_nonneg _))
  have hterm_int : ∀ k ∈ I,
      Integrable (fun t ↦ d t * (c k * deriv (fun u ↦ phiSigma (s k) (u - m k)) t)) volume :=
    fun k hk ↦ (((integrable_deriv_phiSigma_shift' (m k) (hs k hk)).const_mul (c k)).abs.const_mul
      Cd).mono' (((measurable_of_boundedVariationOn hd).mul
        (measurable_const.mul (measurable_deriv _))).aestronglyMeasurable) (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hCd t) (abs_nonneg _))
  rw [stieltjesPenalty_of_boundedVariationOn _ hd, VectorMeasure.integral_finsetSum I hvm_int,
    show (fun t ↦ d t * deriv (fun u ↦ ∑ k ∈ I, c k * phiSigma (s k) (u - m k)) t) =
      fun t ↦ ∑ k ∈ I, d t * (c k * deriv (fun u ↦ phiSigma (s k) (u - m k)) t) from
      funext fun t ↦ by rw [deriv_phiSigma_comb, Finset.mul_sum],
    integral_finsetSum I hterm_int, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show (fun t ↦ c k * phiSigma (s k) (t - m k)) = fun t ↦ c k • phiSigma (s k) (t - m k)
      from rfl, VectorMeasure.integral_fun_smul, smul_eq_mul,
    ← stieltjesPenalty_of_boundedVariationOn _ hd,
    stieltjesPenalty_phiSigma_eq_neg_integral_deriv_aux (hs k hk) (m k) hd,
    show (fun t ↦ d t * (c k * deriv (fun u ↦ phiSigma (s k) (u - m k)) t)) =
      fun t ↦ c k * (d t * deriv (fun u ↦ phiSigma (s k) (u - m k)) t) from funext fun _ ↦ by ring,
    integral_const_mul]; ring

/-- Specialization of `stieltjesPenalty_eq_neg_integral_deriv_of_phiSigma_comb` to a single shifted
kernel `phiSigma h (· - y)`. -/
theorem stieltjesPenalty_phiSigma_eq_neg_integral_deriv {h : ℝ} (hh : 0 < h) (y : ℝ)
    {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    stieltjesPenalty (fun t ↦ phiSigma h (t - y)) d =
      -∫ t, d t * deriv (fun u ↦ phiSigma h (u - y)) t := by
  simpa using stieltjesPenalty_eq_neg_integral_deriv_of_phiSigma_comb
    (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1) (fun _ ↦ y) (fun _ ↦ h) (fun _ _ ↦ hh) hd

/-- Specialization of `stieltjesPenalty_eq_neg_integral_deriv_of_phiSigma_comb` to `kdeEst h x`. -/
theorem stieltjesPenalty_kdeEst_eq_neg_integral_deriv {n : ℕ} {h : ℝ} (hh : 0 < h)
    (x : Fin n → ℝ) {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    stieltjesPenalty (kdeEst h x) d = -∫ t, d t * deriv (kdeEst h x) t := by
  rw [show kdeEst h x = fun t ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * phiSigma h (t - x i) from
    funext fun t ↦ by rw [kdeEst_eq_sum_phiSigma hh, Finset.mul_sum]]
  exact stieltjesPenalty_eq_neg_integral_deriv_of_phiSigma_comb Finset.univ
    (fun _ ↦ (n : ℝ)⁻¹) x (fun _ ↦ h) (fun _ _ ↦ hh) hd

/-- Specialization of `stieltjesPenalty_eq_neg_integral_deriv_of_phiSigma_comb` to
`mixtureDensity a θ`. -/
theorem stieltjesPenalty_mixtureDensity_eq_neg_integral_deriv {a : ℝ} (ha : 0 < a) {n : ℕ}
    (θ : Fin n → ℝ) {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    stieltjesPenalty (mixtureDensity a θ) d = -∫ t, d t * deriv (mixtureDensity a θ) t := by
  rw [show mixtureDensity a θ = fun t ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * phiSigma a (t - θ i) from
    funext fun t ↦ by rw [mixtureDensity_apply, Finset.mul_sum]]
  exact stieltjesPenalty_eq_neg_integral_deriv_of_phiSigma_comb Finset.univ
    (fun _ ↦ (n : ℝ)⁻¹) θ (fun _ ↦ a) (fun _ _ ↦ ha) hd

/-- Fubini representation of `stieltjesPenalty (mixtureDensity √(σ^2 + h^2) θ) d`:
equals the average over `i` of `∫ y, stieltjesPenalty (phiSigma h (· - y)) d ∂N(θ_i, σ^2)`. -/
theorem stieltjesPenalty_mixtureDensity_eq_integral {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h)
    {n : ℕ} (θ : Fin n → ℝ) {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ y : ℝ,
        stieltjesPenalty (fun t ↦ phiSigma h (t - y)) d ∂gaussianReal (θ i) (sigmaSq σ) := by
  let v := √(σ ^ 2 + h ^ 2); have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hv_sq : v ^ 2 = σ ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨Cd, hCd⟩ := boundedVariationOn_abs_bound' hd
  have hd_meas : Measurable d := measurable_of_boundedVariationOn hd
  rw [stieltjesPenalty_mixtureDensity_eq_avg hv_pos θ hd]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; generalize θ i = μ
  let μG := gaussianReal μ (sigmaSq σ)
  let F : ℝ → ℝ → ℝ := fun y t ↦ d t * ((t - y) / h ^ 2 * phiSigma h (t - y))
  have hpen_y (y : ℝ) : stieltjesPenalty (fun t ↦ phiSigma h (t - y)) d = ∫ t : ℝ, F y t := by
    rw [stieltjesPenalty_phiSigma_eq_neg_integral_deriv hh y hd, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp [F]; rw [deriv_phiSigma_shift_apply]; ring)
  have hF_meas : Measurable (Function.uncurry F) :=
    (hd_meas.comp measurable_snd).mul (((continuous_snd.sub continuous_fst).div_const _).mul
      ((continuous_phiSigma h).comp (continuous_snd.sub continuous_fst))).measurable
  have hF_int_y (y : ℝ) : Integrable (fun t ↦ F y t) volume :=
    (((integrable_score_phiSigma hh).comp_sub_right y).abs.const_mul Cd).mono'
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        dsimp only [F]; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hCd t) (abs_nonneg _))
  have hF_prod : Integrable (Function.uncurry F) (μG.prod volume) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ hF_int_y, (integrable_const (Cd * ∫ z : ℝ,
      |z / h ^ 2 * phiSigma h z|)).mono' hF_meas.aestronglyMeasurable.norm.integral_prod_right'
        (ae_of_all _ fun y ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← integral_const_mul,
      ← integral_sub_right_eq_self (fun t ↦ Cd * |t / h ^ 2 * phiSigma h t|) y]
    refine integral_mono (hF_int_y y).norm (((integrable_score_phiSigma hh).abs.comp_sub_right
      y).const_mul Cd) fun t ↦ ?_
    dsimp only [F, Function.uncurry, Function.comp_def, Pi.abs_apply]; rw [Real.norm_eq_abs]
    exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hCd t) (abs_nonneg _))
  simp_rw [hpen_y]; rw [integral_integral_swap hF_prod]
  have hinner (t : ℝ) : (∫ y : ℝ, F y t ∂μG) = d t * ((t - μ) / v ^ 2 * phiSigma v (t - μ)) := by
    let v2 := σ ^ 2 + h ^ 2; let m := (h ^ 2 * μ + σ ^ 2 * t) / v2
    let s : ℝ≥0 := ⟨σ ^ 2 * h ^ 2 / v2, by positivity⟩
    have hs_ne : s ≠ 0 := by
      rw [← NNReal.coe_ne_zero]; exact (div_pos (by positivity) (by positivity)).ne'
    rw [show (fun y : ℝ ↦ F y t) = fun y ↦ (d t / h ^ 2) * ((t - y) * phiSigma h (t - y))
        from funext fun y ↦ by dsimp [F]; ring, integral_const_mul,
      integral_gaussianReal_eq_integral_smul (sigmaSq_ne_zero_iff.mpr hσ.ne'),
      show (fun y : ℝ ↦ gaussianPDFReal μ (sigmaSq σ) y • ((t - y) * phiSigma h (t - y))) =
        fun y ↦ phiSigma v (t - μ) • (gaussianPDFReal m s y • (t - y)) from funext fun y ↦ by
          simp only [smul_eq_mul]
          have hcomp := gaussianPDFReal_mul_phiSigma_eq hσ hh μ t y; dsimp only at hcomp
          rw [← mul_assoc, mul_right_comm _ (t - y), hcomp]; ring,
      integral_smul, ← integral_gaussianReal_eq_integral_smul hs_ne, smul_eq_mul,
      show ∫ y : ℝ, t - y ∂gaussianReal m s = t - m by
        change ∫ y : ℝ, t - id y ∂gaussianReal m s = t - m
        rw [integral_sub (integrable_const t) ((memLp_id_gaussianReal 1).integrable le_rfl),
          integral_const, probReal_univ, one_smul]; congr 1; exact integral_id_gaussianReal,
      show t - m = h ^ 2 * (t - μ) / v ^ 2 by
        dsimp only [m, v2]; rw [hv_sq]; field_simp [(by positivity : σ ^ 2 + h ^ 2 ≠ 0)]; ring]
    field_simp [hh.ne']
  simp_rw [hinner]; rw [stieltjesPenalty_phiSigma_eq_neg_integral_deriv hv_pos μ hd, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp; rw [deriv_phiSigma_shift_apply]; ring)

end ConvolutionAndFubini

/-! ### 3. Random Error Bound for `classC0` and `classGnh` -/

section RandomPenaltyError

private lemma eVariationOn_phiSigma_sub_le {h : ℝ} (hh : 0 < h) (t : ℝ) :
    eVariationOn (fun y ↦ phiSigma h (t - y)) Set.univ ≤
      ENNReal.ofReal (2 * (√(2 * π * h ^ 2))⁻¹) := by
  let φ : ℝ → ℝ := fun y ↦ phiSigma h (t - y); let Mh := (√(2 * π * h ^ 2))⁻¹
  have hbd : ∀ y, |φ y| ≤ Mh := fun y ↦
    (abs_of_nonneg (phiSigma_nonneg _ _)).symm ▸ phiSigma_le_inv_sqrt hh _
  have hmono_left : MonotoneOn φ (Iic t) := fun a _ b hb hab ↦ by
    simpa only [φ, phiSigma_def, sub_zero] using TauCeti.Probability.antitoneOn_gaussianPDFReal 0
      (sigmaSq h) (sub_nonneg.mpr hb) (sub_nonneg.mpr (hab.trans hb)) (sub_le_sub_left hab t)
  have hanti_right : AntitoneOn φ (Ici t) := fun a ha b _ hab ↦ by
    dsimp only [φ]; rw [← phiSigma_neg h (t - a), neg_sub, ← phiSigma_neg h (t - b), neg_sub]
    simpa only [phiSigma_def, sub_zero] using TauCeti.Probability.antitoneOn_gaussianPDFReal 0
      (sigmaSq h) (sub_nonneg.mpr ha) (sub_nonneg.mpr (ha.trans hab)) (sub_le_sub_right hab t)
  have hvar_left : eVariationOn φ (Iic t) ≤ ENNReal.ofReal Mh := by
    rw [eVariationOn.eq_biSup_inter_Icc]; refine iSup₂_le fun p hp ↦ ?_
    rw [hmono_left.eVariationOn_eq hp.1 hp.2.1]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [phiSigma_nonneg h (t - p.1), hbd p.2, le_abs_self (φ p.2)])
  have hvar_right : eVariationOn φ (Ici t) ≤ ENNReal.ofReal Mh := by
    rw [← eVariationOn.neg (f := φ), eVariationOn.eq_biSup_inter_Icc]
    have hanti' : MonotoneOn (-φ) (Ici t) := hanti_right.neg
    refine iSup₂_le fun p hp ↦ ?_; rw [hanti'.eVariationOn_eq hp.1 hp.2.1]
    exact ENNReal.ofReal_le_ofReal (by
      simp only [Pi.neg_apply, neg_sub_neg]
      linarith [phiSigma_nonneg h (t - p.2), hbd p.1, le_abs_self (φ p.1)])
  rw [← Iic_union_Ici (a := t)]
  exact (eVariationOn.union φ isGreatest_Iic isLeast_Ici).trans_le ((add_le_add hvar_left
    hvar_right).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]))

/-- Uniform boundedness and total-variation inheritance in $\mathcal{G}_{n,h}$
(`supplement.tex:807-829`): for `0 < h` and `eVariationOn d Set.univ ≤ ENNReal.ofReal L`,
`g y = stieltjesPenalty (phiSigma h (· - y)) d` has sup-norm `≤ (√(2πh^2))⁻¹ * L` and
`eVariationOn g Set.univ ≤ ENNReal.ofReal (2 * (√(2πh^2))⁻¹ * L)`. -/
theorem eVariationOn_stieltjesPenalty_phiSigma_le {h : ℝ} (hh : 0 < h) {d : ℝ → ℝ}
    (hd : BoundedVariationOn d Set.univ) {L : ℝ} (hL : 0 ≤ L)
    (hd_var : eVariationOn d Set.univ ≤ ENNReal.ofReal L) :
    (∀ y, |stieltjesPenalty (fun t ↦ phiSigma h (t - y)) d| ≤ (√(2 * π * h ^ 2))⁻¹ * L) ∧
      eVariationOn (fun y ↦ stieltjesPenalty (fun t ↦ phiSigma h (t - y)) d) Set.univ ≤
        ENNReal.ofReal (2 * (√(2 * π * h ^ 2))⁻¹ * L) := by
  let Mh := (√(2 * π * h ^ 2))⁻¹
  have hvar_real : (eVariationOn d Set.univ).toReal ≤ L := by
    simpa [ENNReal.toReal_ofReal hL] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hd_var
  refine ⟨fun y ↦ (stieltjesPenalty_abs_le hd fun t ↦ by
    rw [abs_of_nonneg (phiSigma_nonneg _ _)]; exact phiSigma_le_inv_sqrt hh _).trans
    (mul_le_mul_of_nonneg_left hvar_real (by positivity)), ?_⟩
  let g : ℝ → ℝ := fun y ↦ stieltjesPenalty (fun t ↦ phiSigma h (t - y)) d
  have hφ_int : ∀ y : ℝ, hd.vectorMeasure.Integrable (fun t ↦ phiSigma h (t - y)) := fun y ↦
    integrable_vectorMeasure_of_bound' hd
      ((continuous_phiSigma h).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (fun t ↦ by rw [abs_of_nonneg (phiSigma_nonneg _ _)]; exact phiSigma_le_inv_sqrt hh _)
  refine iSup_le fun ⟨p, u, hu, _⟩ ↦ ?_
  have hdiff_le (k : ℕ) : |g (u (k + 1)) - g (u k)| ≤
      ∫ t, |phiSigma h (t - u (k + 1)) - phiSigma h (t - u k)| ∂hd.vectorMeasure.variation := by
    dsimp only [g]
    rw [stieltjesPenalty_of_boundedVariationOn _ hd, stieltjesPenalty_of_boundedVariationOn _ hd,
      ← VectorMeasure.integral_fun_sub (hφ_int (u (k + 1))) (hφ_int (u k))]
    simpa only [Real.norm_eq_abs, ContinuousLinearMap.opNorm_mul, one_mul] using
      VectorMeasure.norm_integral_le_integral_norm (μ := hd.vectorMeasure)
        (B := ContinuousLinearMap.mul ℝ ℝ)
        (f := fun t ↦ phiSigma h (t - u (k + 1)) - phiSigma h (t - u k))
  have hpt_sum (t : ℝ) :
      ∑ k ∈ Finset.range p, |phiSigma h (t - u (k + 1)) - phiSigma h (t - u k)| ≤ 2 * Mh := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    simpa only [edist_dist, Real.dist_eq] using (eVariationOn.sum_le
      (f := fun y ↦ phiSigma h (t - y)) (s := Set.univ) (n := p) hu
      (fun _ ↦ trivial)).trans (eVariationOn_phiSigma_sub_le hh t)
  have hreal_sum : ∑ k ∈ Finset.range p, |g (u (k + 1)) - g (u k)| ≤ 2 * Mh * L :=
    (Finset.sum_le_sum fun k _ ↦ hdiff_le k).trans <| (integral_finsetSum (Finset.range p)
      fun k _ ↦ ((hφ_int (u (k + 1))).sub (hφ_int (u k))).abs).symm.trans_le <|
      (integral_mono (integrable_finsetSum _ fun k _ ↦ ((hφ_int (u (k + 1))).sub
        (hφ_int (u k))).abs) (integrable_const _) hpt_sum).trans (by
          rw [integral_const, smul_eq_mul, mul_comm, measureReal_def]
          exact mul_le_mul_of_nonneg_left
            ((ENNReal.toReal_mono hd hd.variation_vectorMeasure_univ_le).trans hvar_real)
            (by positivity))
  simpa only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    using ENNReal.ofReal_le_ofReal hreal_sum

/-- Functions bounded in absolute value by `1 / 2` with total variation at most `1` on `ℝ`. -/
def halfUnitBVClass : Set (ℝ → ℝ) :=
  {w | (∀ t, |w t| ≤ 1 / 2) ∧ eVariationOn w Set.univ ≤ 1}

@[simp]
theorem mem_halfUnitBVClass_iff {w : ℝ → ℝ} :
    w ∈ halfUnitBVClass ↔ (∀ t, |w t| ≤ 1 / 2) ∧ eVariationOn w Set.univ ≤ 1 := Iff.rfl

/-- Inclusion `halfUnitBVClass ⊆ unitBVClass`. -/
theorem halfUnitBVClass_subset_unitBVClass : halfUnitBVClass ⊆ unitBVClass :=
  fun _ hw ↦ mem_unitBVClass_iff.mpr
    ⟨fun t ↦ ((mem_halfUnitBVClass_iff.mp hw).1 t).trans (by norm_num),
      (mem_halfUnitBVClass_iff.mp hw).2⟩

/-- Every function in `halfUnitBVClass` has finite total variation on `ℝ`. -/
theorem bddVar_of_halfUnitBV {w : ℝ → ℝ} (hw : w ∈ halfUnitBVClass) :
    BoundedVariationOn w Set.univ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mem_halfUnitBVClass_iff.mp hw).2

/-- The constant zero function lies in `halfUnitBVClass`. -/
theorem zero_mem_halfUnitBVClass : (fun _ : ℝ ↦ (0 : ℝ)) ∈ halfUnitBVClass :=
  mem_halfUnitBVClass_iff.mpr ⟨fun _ ↦ by norm_num, by
    rw [(eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self _]; exact bot_le⟩

/-- Nonnegativity of `lambdaBound hn b x` whenever `0 ≤ b`. -/
theorem lambdaBound_nonneg {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) (x : Fin n → ℝ) :
    0 ≤ lambdaBound hn b x := by
  rw [lambdaBound_def]; linarith [sampleMin_le_sampleMax hn x]

private lemma eVariationOn_affine_le (c L : ℝ) (w : ℝ → ℝ) :
    eVariationOn (fun t ↦ c + L * w t) Set.univ ≤ ENNReal.ofReal |L| * eVariationOn w Set.univ := by
  let K : ℝ≥0 := ⟨|L|, abs_nonneg L⟩
  have hlip : LipschitzWith K (fun y : ℝ ↦ c + L * y) := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [Real.dist_eq, Real.dist_eq, show c + L * u - (c + L * v) = L * (u - v) by ring, abs_mul]
    rfl
  exact (hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ w univ)).trans_eq
    (by rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg L)]; rfl)

private lemma mixtureDensity_abs_le {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (t : ℝ) : |mixtureDensity a θ t| ≤ (√(2 * π * a ^ 2))⁻¹ := by
  rw [abs_of_nonneg (mixtureDensity_pos ha hn θ t).le, mixtureDensity_apply]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ phiSigma_le_inv_sqrt ha _)
    (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']

/-- Pointwise uniform upper bound on the Gaussian KDE `|kdeEst h x t| ≤ (√(2 * π * h ^ 2))⁻¹`. -/
theorem kdeEst_abs_le {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ) (t : ℝ) :
    |kdeEst h x t| ≤ (√(2 * π * h ^ 2))⁻¹ := by
  simpa only [mixtureDensity_apply, kdeEst_eq_sum_phiSigma hh] using mixtureDensity_abs_le hh hn x t

/-- Lipschitz sensitivity of `x ↦ stieltjesPenalty (kdeEst h x) w` with respect to `x`. -/
theorem stieltjesPenalty_kdeEst_sub_le {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw : BoundedVariationOn w Set.univ) (x y : Fin n → ℝ) :
    |stieltjesPenalty (kdeEst h x) w - stieltjesPenalty (kdeEst h y) w| ≤
      (eVariationOn w Set.univ).toReal * ((h * √(2 * π * h ^ 2))⁻¹ * dist x y) := by
  have hL_deriv : ∀ u : ℝ, |deriv (phiSigma h) u| ≤ (h * √(2 * π * h ^ 2))⁻¹ := fun u ↦ by
    rw [deriv_phiSigma, abs_mul, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hh),
      abs_of_nonneg (phiSigma_nonneg _ _), phiSigma_eq,
      show |u| / h ^ 2 * ((√(2 * π * h ^ 2))⁻¹ * Real.exp (-u ^ 2 / (2 * h ^ 2))) =
        (h * √(2 * π * h ^ 2))⁻¹ * (|u| / h * Real.exp (-u ^ 2 / (2 * h ^ 2))) by
          field_simp [hh.ne']]
    have h1 : |u| / h ≤ Real.exp (|u| ^ 2 / (2 * h ^ 2)) := by
      have := add_one_le_exp (|u| ^ 2 / (2 * h ^ 2))
      nlinarith [sq_nonneg (|u| / h - 1), show (|u| / h) ^ 2 = 2 * (|u| ^ 2 / (2 * h ^ 2)) by ring]
    exact mul_le_of_le_one_right (by positivity) ((mul_le_mul_of_nonneg_right h1
      (Real.exp_pos _).le).trans_eq (by
        rw [← Real.exp_add, sq_abs, show u ^ 2 / (2 * h ^ 2) + -u ^ 2 / (2 * h ^ 2) = 0 by ring,
          Real.exp_zero]))
  have hphi_lip (a b : ℝ) : |phiSigma h a - phiSigma h b| ≤ (h * √(2 * π * h ^ 2))⁻¹ * |a - b| := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using Convex.norm_image_sub_le_of_norm_deriv_le
      (f := phiSigma h) (C := (h * √(2 * π * h ^ 2))⁻¹) (s := Set.univ)
      (fun u _ ↦ (hasDerivAt_phiSigma h u).differentiableAt)
      (fun u _ ↦ by simpa [Real.norm_eq_abs] using hL_deriv u) convex_univ (mem_univ b) (mem_univ a)
  have hkde_bd (t : ℝ) : |kdeEst h x t - kdeEst h y t| ≤ (h * √(2 * π * h ^ 2))⁻¹ * dist x y := by
    rw [kdeEst_eq_sum_phiSigma hh, kdeEst_eq_sum_phiSigma hh, ← mul_sub, ← Finset.sum_sub_distrib]
    exact abs_inv_nat_sum_le hn fun i ↦ (hphi_lip (t - x i) (t - y i)).trans (by
      rw [show (t - x i) - (t - y i) = y i - x i by ring, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        ((Real.dist_eq (x i) (y i)) ▸ dist_le_pi_dist x y i) (by positivity))
  have hkde_int (z : Fin n → ℝ) : hw.vectorMeasure.Integrable (kdeEst h z) :=
    integrable_vectorMeasure_of_bound' hw (continuous_kdeEst h z).aestronglyMeasurable
      (kdeEst_abs_le hn hh z)
  rw [stieltjesPenalty_of_boundedVariationOn _ hw, stieltjesPenalty_of_boundedVariationOn _ hw,
    ← VectorMeasure.integral_fun_sub (hkde_int x) (hkde_int y)]
  have hnorm := VectorMeasure.norm_integral_le_of_norm_le_const (μ := hw.vectorMeasure)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := fun t ↦ kdeEst h x t - kdeEst h y t)
    (C := (h * √(2 * π * h ^ 2))⁻¹ * dist x y)
    (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using hkde_bd t)
  rw [ContinuousLinearMap.opNorm_mul, mul_one] at hnorm; rw [mul_comm (eVariationOn w _).toReal]
  exact hnorm.trans (mul_le_mul_of_nonneg_left (by
    rw [measureReal_def]; exact ENNReal.toReal_mono hw hw.variation_vectorMeasure_univ_le)
    (mul_nonneg (by positivity) dist_nonneg))

/-- Affine scaling invariance of `stieltjesPenalty` against any continuous bounded function. -/
theorem stieltjesPenalty_shift_smul {φ w : ℝ → ℝ} (hφ_cont : Continuous φ) {M : ℝ}
    (hφ_bd : ∀ t, |φ t| ≤ M) (hw : BoundedVariationOn w Set.univ) (c L : ℝ) :
    stieltjesPenalty φ (fun t ↦ c + L * w t) = L * stieltjesPenalty φ w := by
  have hc_bv : BoundedVariationOn (fun _ : ℝ ↦ c) Set.univ := ne_top_of_le_ne_top
    ENNReal.zero_ne_top ((eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self c).le
  have hLw_bv : BoundedVariationOn (L • w) Set.univ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw) (by
      rw [show L • w = fun t ↦ 0 + L * w t from funext fun t ↦ by simp]
      exact eVariationOn_affine_le 0 L w)
  rw [show (fun t ↦ c + L * w t) = (fun _ ↦ c) + (L • w) from rfl, stieltjesPenalty_add hc_bv hLw_bv
      (integrable_vectorMeasure_of_bound' hc_bv hφ_cont.aestronglyMeasurable hφ_bd)
      (integrable_vectorMeasure_of_bound' hLw_bv hφ_cont.aestronglyMeasurable hφ_bd),
    stieltjesPenalty_const, zero_add, stieltjesPenalty_smul φ L hw]

/-- Scaling representation of any `d ∈ classC0 hn b x` by an element of `halfUnitBVClass`. -/
theorem exists_halfUnitBVClass_of_mem_classC0 {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    {x : Fin n → ℝ} {d : ℝ → ℝ} (hd : d ∈ classC0 hn b x) :
    ∃ w ∈ halfUnitBVClass,
      ∀ t, d t = (sampleMin hn x + sampleMax hn x) / 2 + lambdaBound hn b x * w t := by
  let c := (sampleMin hn x + sampleMax hn x) / 2; let L := lambdaBound hn b x
  have hL : 0 ≤ L := lambdaBound_nonneg hn hb x
  have hd_mem := mem_classC0_iff.mp hd
  rcases eq_or_lt_of_le hL with h0 | hL_pos
  · refine ⟨fun _ ↦ 0, zero_mem_halfUnitBVClass, fun t ↦ ?_⟩
    dsimp only [L] at h0; rw [← h0, zero_mul, add_zero]; rw [lambdaBound_def] at h0
    linarith [(hd_mem.1 t).1, (hd_mem.1 t).2]
  · refine ⟨fun t ↦ (d t - c) / L, mem_halfUnitBVClass_iff.mpr ⟨fun t ↦ abs_le.mpr
      ⟨(le_div_iff₀ hL_pos).mpr (by dsimp [c, L]; rw [lambdaBound_def]; linarith [(hd_mem.1 t).1]),
       (div_le_iff₀ hL_pos).mpr (by dsimp [c, L]; rw [lambdaBound_def]; linarith [(hd_mem.1 t).2])⟩,
      ?_⟩, fun t ↦ by dsimp only [c, L]; rw [mul_div_cancel₀ _ hL_pos.ne', add_sub_cancel]⟩
    rw [show (fun t ↦ (d t - c) / L) = fun t ↦ -c / L + L⁻¹ * d t from funext fun t ↦ by ring]
    exact (eVariationOn_affine_le (-c / L) L⁻¹ d).trans ((mul_le_mul_of_nonneg_left hd_mem.2
      zero_le).trans_eq (by rw [abs_of_pos (inv_pos.mpr hL_pos),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hL), inv_mul_cancel₀ hL_pos.ne', ENNReal.ofReal_one]))

/-- Every affine rescaling of a `halfUnitBVClass` element lies in `classC0 hn b x`. -/
theorem mem_classC0_of_mem_halfUnitBVClass {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → ℝ) {w : ℝ → ℝ} (hw : w ∈ halfUnitBVClass) :
    (fun t ↦ (sampleMin hn x + sampleMax hn x) / 2 + lambdaBound hn b x * w t) ∈
      classC0 hn b x := by
  let c := (sampleMin hn x + sampleMax hn x) / 2; let L := lambdaBound hn b x
  have hL : 0 ≤ L := lambdaBound_nonneg hn hb x
  have hw_mem := mem_halfUnitBVClass_iff.mp hw
  refine mem_classC0_iff.mpr ⟨fun t ↦ ?_, (eVariationOn_affine_le c L w).trans ?_⟩
  · have hle := abs_le.mp (show |L * w t| ≤ L / 2 by
      rw [abs_mul, abs_of_nonneg hL]; linarith [mul_le_mul_of_nonneg_left (hw_mem.1 t) hL])
    dsimp only [c, L] at hle ⊢; rw [lambdaBound_def] at hle ⊢; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg hL]; exact (mul_le_mul_of_nonneg_left hw_mem.2 zero_le).trans_eq (mul_one _)

private lemma mul_sSup_eq_sSup_image {c : ℝ} (hc : 0 ≤ c) {S : Set ℝ} (hS_ne : S.Nonempty)
    (hS_bd : BddAbove S) : c * sSup S = sSup ((fun s ↦ c * s) '' S) := by
  have himg_bd : BddAbove ((fun s ↦ c * s) '' S) :=
    let ⟨M, hM⟩ := hS_bd
    ⟨c * M, by rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hs) hc⟩
  refine le_antisymm ?_ (csSup_le (hS_ne.image _)
    (by rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hS_bd hs) hc))
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_mul]; obtain ⟨s, hs⟩ := hS_ne; exact le_csSup himg_bd ⟨s, hs, zero_mul s⟩
  · rw [← le_div_iff₀' hc_pos]
    exact csSup_le hS_ne fun s hs ↦ (le_div_iff₀' hc_pos).mpr (le_csSup himg_bd ⟨s, hs, rfl⟩)

private lemma continuous_mixtureDensity {a : ℝ} {n : ℕ} (θ : Fin n → ℝ) :
    Continuous (mixtureDensity a θ) := by
  rw [show mixtureDensity a θ = fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, phiSigma a (t - θ i) from
    funext (mixtureDensity_apply a θ)]
  refine continuous_const.mul ?_; generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert _ _ hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((continuous_phiSigma a).comp (continuous_id.sub continuous_const)).add ih

private lemma bddAbove_halfUnitBVClass_penalty_err {v h : ℝ} (hv_pos : 0 < v) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) (θ x : Fin n → ℝ) :
    BddAbove ((fun w ↦ |stieltjesPenalty (mixtureDensity v θ) w -
      stieltjesPenalty (kdeEst h x) w|) '' halfUnitBVClass) := by
  refine ⟨(√(2 * π * v ^ 2))⁻¹ + (√(2 * π * h ^ 2))⁻¹, ?_⟩; rintro _ ⟨w, hw, rfl⟩
  have hw_bv := bddVar_of_halfUnitBV hw
  have hvar : (eVariationOn w Set.univ).toReal ≤ 1 := by
    simpa [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (mem_halfUnitBVClass_iff.mp hw).2
  exact (abs_sub _ _).trans (add_le_add
    ((stieltjesPenalty_abs_le hw_bv (mixtureDensity_abs_le hv_pos hn θ)).trans
      (mul_le_of_le_one_right (by positivity) hvar))
    ((stieltjesPenalty_abs_le hw_bv (kdeEst_abs_le hn hh x)).trans
      (mul_le_of_le_one_right (by positivity) hvar)))

private lemma classC0_penalty_err_sup_eq {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) (θ x : Fin n → ℝ) :
    let v := √(σ ^ 2 + h ^ 2)
    sSup ((fun d ↦ |stieltjesPenalty (mixtureDensity v θ) d -
        stieltjesPenalty (kdeEst h x) d|) '' classC0 hn b x) =
      lambdaBound hn b x * sSup ((fun w ↦ |stieltjesPenalty (mixtureDensity v θ) w -
        stieltjesPenalty (kdeEst h x) w|) '' halfUnitBVClass) := by
  intro v; have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hL_nn : 0 ≤ lambdaBound hn b x := lambdaBound_nonneg hn hb x
  have hhalf_eq : ∀ w ∈ halfUnitBVClass,
      |stieltjesPenalty (mixtureDensity v θ)
          (fun t ↦ (sampleMin hn x + sampleMax hn x) / 2 + lambdaBound hn b x * w t) -
        stieltjesPenalty (kdeEst h x)
          (fun t ↦ (sampleMin hn x + sampleMax hn x) / 2 + lambdaBound hn b x * w t)| =
      lambdaBound hn b x * |stieltjesPenalty (mixtureDensity v θ) w -
        stieltjesPenalty (kdeEst h x) w| := fun w hw ↦ by
    have hw_bv := bddVar_of_halfUnitBV hw
    rw [stieltjesPenalty_shift_smul (continuous_mixtureDensity θ)
        (mixtureDensity_abs_le hv_pos hn θ) hw_bv,
      stieltjesPenalty_shift_smul (continuous_kdeEst h x) (kdeEst_abs_le hn hh x) hw_bv,
      ← mul_sub, abs_mul, abs_of_nonneg hL_nn]
  have himg_eq : (fun d ↦ |stieltjesPenalty (mixtureDensity v θ) d -
        stieltjesPenalty (kdeEst h x) d|) '' classC0 hn b x =
      (fun s ↦ lambdaBound hn b x * s) '' ((fun w ↦ |stieltjesPenalty (mixtureDensity v θ) w -
        stieltjesPenalty (kdeEst h x) w|) '' halfUnitBVClass) := by
    ext r; constructor
    · rintro ⟨d, hd, rfl⟩; obtain ⟨w, hw, hdw⟩ := exists_halfUnitBVClass_of_mem_classC0 hn hb hd
      exact ⟨_, ⟨w, hw, rfl⟩, by dsimp only; rw [← hhalf_eq w hw, ← funext hdw]⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, mem_classC0_of_mem_halfUnitBVClass hn hb x hw, hhalf_eq w hw⟩
  have hne : ((fun w ↦ |stieltjesPenalty (mixtureDensity v θ) w -
      stieltjesPenalty (kdeEst h x) w|) '' halfUnitBVClass).Nonempty :=
    ⟨_, _, zero_mem_halfUnitBVClass, rfl⟩
  rw [himg_eq]; exact (mul_sSup_eq_sSup_image hL_nn hne
    (bddAbove_halfUnitBVClass_penalty_err hv_pos hh hn θ x)).symm

private lemma sup'_abs_sub_sq_eq {n : ℕ} (hn : 0 < n) (θ x : Fin n → ℝ) :
    (Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ |x i - θ i|)) ^ 2 =
      Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ (x i - θ i) ^ 2) := by
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty' hn) (fun i ↦ |x i - θ i|)
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rw [show Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ |x i - θ i|) = |x i₀ - θ i₀|
      from heq, sq_abs]; exact Finset.le_sup' (fun i ↦ (x i - θ i) ^ 2) hi₀
  · rw [← sq_abs (x i - θ i)]; exact pow_le_pow_left₀ (abs_nonneg _)
      (Finset.le_sup' (fun j ↦ |x j - θ j|) (Finset.mem_univ i)) 2

private lemma memLp_sup'_abs_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    MemLp (fun ω ↦ Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ |X i ω - θ i|)) 2 P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmeas : AEMeasurable
      (fun ω ↦ Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ |X i ω - θ i|)) P := by
    rw [show (fun ω ↦ Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ |X i ω - θ i|)) =
        fun ω ↦ ⨆ i : Fin n, |X i ω - θ i| from
      funext fun ω ↦ Finset.sup'_univ_eq_ciSup (fun i ↦ |X i ω - θ i|)]
    exact AEMeasurable.iSup fun i ↦
      continuous_abs.measurable.comp_aemeasurable ((hlaw i).aemeasurable.sub_const _)
  exact (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr (by
    rw [show (fun ω ↦ (Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ |X i ω - θ i|)) ^ 2) =
        fun ω ↦ Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ (X i ω - θ i) ^ 2) from
      funext fun ω ↦ sup'_abs_sub_sq_eq hn θ (fun i ↦ X i ω)]
    exact integrable_sup'_sq_sub hn θ hlaw)

private lemma bddAbove_unitBVClass_emp {n : ℕ} (hn : 0 < n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (x : Fin n → ℝ) :
    BddAbove ((fun u : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (u (x i) - ∫ y, u y ∂μ i)|) '' unitBVClass) := by
  refine ⟨2, ?_⟩; rintro _ ⟨u, hu, rfl⟩; refine abs_inv_nat_sum_le hn fun i ↦ (abs_sub _ _).trans ?_
  have hu_mem := mem_unitBVClass_iff.mp hu
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (μ i) := integrable_const 1
  have hint : |∫ y, u y ∂μ i| ≤ 1 := abs_integral_le_integral_abs.trans (by
    simpa using integral_mono (h1.mono' (measurable_of_boundedVariationOn
      (ne_top_of_le_ne_top ENNReal.one_ne_top hu_mem.2)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hu_mem.1 y)).abs h1
      fun y ↦ hu_mem.1 y)
  linarith [hu_mem.1 (x i), hint]

private lemma classC0_penalty_err_envelope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) {b C_n : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    let v := √(σ ^ 2 + h ^ 2)
    let F : (Fin n → ℝ) → ℝ := fun x ↦ sSup ((fun d ↦ |stieltjesPenalty (mixtureDensity v θ) d -
      stieltjesPenalty (kdeEst h x) d|) '' classC0 hn b x)
    let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ |X i ω - θ i|)
    let U : Ω → ℝ := fun ω ↦ sSup ((fun u : ℝ → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n,
      (u (X i ω) - ∫ y, u y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)
    Measurable F ∧ MemLp (fun ω ↦ M ω + C_n + b) 2 P ∧ MemLp U 2 P ∧
      ∀ ω, 0 ≤ F (fun i ↦ X i ω) ∧ F (fun i ↦ X i ω) ≤
        2 * (2 * (√(2 * π * h ^ 2))⁻¹) * (M ω + C_n + b) * U ω := by
  intro v F M U; have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  let H : (Fin n → ℝ) → ℝ := fun x ↦ sSup ((fun w ↦ |stieltjesPenalty (mixtureDensity v θ) w -
    stieltjesPenalty (kdeEst h x) w|) '' halfUnitBVClass)
  let K : ℝ≥0 := ⟨(h * √(2 * π * h ^ 2))⁻¹, by positivity⟩
  have hH_lip : LipschitzWith K H := by
    have hK : (K : ℝ) = (h * √(2 * π * h ^ 2))⁻¹ := rfl
    have hle : ∀ x y : Fin n → ℝ, H x ≤ H y + (K : ℝ) * dist x y := fun x y ↦ by
      rw [hK]; refine csSup_le ⟨_, _, zero_mem_halfUnitBVClass, rfl⟩ ?_; rintro _ ⟨w, hw, rfl⟩
      have hvar : (eVariationOn w Set.univ).toReal ≤ 1 := by
        simpa [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (mem_halfUnitBVClass_iff.mp hw).2
      have h1 : |stieltjesPenalty (mixtureDensity v θ) w - stieltjesPenalty (kdeEst h x) w| -
          |stieltjesPenalty (mixtureDensity v θ) w - stieltjesPenalty (kdeEst h y) w| ≤
          |stieltjesPenalty (kdeEst h x) w - stieltjesPenalty (kdeEst h y) w| := by
        simpa [sub_sub_sub_cancel_left, abs_sub_comm] using abs_sub_abs_le_abs_sub
          (stieltjesPenalty (mixtureDensity v θ) w - stieltjesPenalty (kdeEst h x) w)
          (stieltjesPenalty (mixtureDensity v θ) w - stieltjesPenalty (kdeEst h y) w)
      linarith [h1.trans ((stieltjesPenalty_kdeEst_sub_le hn hh (bddVar_of_halfUnitBV hw) x y).trans
        (mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hvar)),
        le_csSup (bddAbove_halfUnitBVClass_penalty_err hv_pos hh hn θ y) ⟨w, hw, rfl⟩]
    exact LipschitzWith.of_dist_le_mul fun x y ↦ by rw [Real.dist_eq, abs_sub_le_iff]; exact
      ⟨by linarith [hle x y], by linarith [(hle y x).trans_eq (by rw [dist_comm])]⟩
  have hF_meas : Measurable F := by
    rw [show F = fun x ↦ lambdaBound hn b x * H x from
      funext fun x ↦ classC0_penalty_err_sup_eq hσ hh hn hb θ x]
    exact (((measurable_sampleMax hn).sub (measurable_sampleMin hn)).add_const _).mul
      hH_lip.continuous.measurable
  have hU2_int : Integrable (fun ω ↦ (U ω) ^ 2) P := integrable_sup_unitBVClass_sq hn θ hindep hlaw
  have hU_mem2 : MemLp U 2 P := (memLp_two_iff_integrable_sq (by
    rw [show U = fun ω ↦ √((U ω) ^ 2) from funext fun ω ↦ (Real.sqrt_sq
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))).symm]
    exact continuous_sqrt.comp_aestronglyMeasurable hU2_int.aestronglyMeasurable)).mpr hU2_int
  let Dh := 2 * (√(2 * π * h ^ 2))⁻¹; have hDh_pos : 0 < Dh := by positivity
  have hH_le : ∀ x : Fin n → ℝ, H x ≤ Dh * sSup ((fun u : ℝ → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n,
      (u (x i) - ∫ y, u y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass) := fun x ↦ by
    refine csSup_le ⟨_, _, zero_mem_halfUnitBVClass, rfl⟩ ?_; rintro _ ⟨w, hw, rfl⟩
    have hw_bv := bddVar_of_halfUnitBV hw
    have hev := eVariationOn_stieltjesPenalty_phiSigma_le hh hw_bv zero_le_one
      (by simpa [ENNReal.ofReal_one] using (mem_halfUnitBVClass_iff.mp hw).2)
    let g : ℝ → ℝ := fun y ↦ stieltjesPenalty (fun t ↦ phiSigma h (t - y)) w
    let u : ℝ → ℝ := fun y ↦ Dh⁻¹ * g y
    have hu_mem : u ∈ unitBVClass := mem_unitBVClass_iff.mpr ⟨fun y ↦ by
      dsimp only [u, g, Dh]; rw [abs_mul, abs_of_pos (inv_pos.mpr hDh_pos)]
      refine (mul_le_mul_of_nonneg_left (by simpa using hev.1 y) (by positivity)).trans ?_
      rw [show (2 * (√(2 * π * h ^ 2))⁻¹)⁻¹ * (√(2 * π * h ^ 2))⁻¹ = 1 / 2 by
        field_simp [(by positivity : (√(2 * π * h ^ 2))⁻¹ ≠ 0)]]; norm_num, by
      rw [show u = fun t ↦ 0 + Dh⁻¹ * g t from funext fun t ↦ by dsimp [u]; ring]
      exact (eVariationOn_affine_le 0 Dh⁻¹ g).trans ((mul_le_mul_of_nonneg_left
        (by simpa only [mul_one] using hev.2) zero_le).trans_eq (by
          rw [abs_of_pos (inv_pos.mpr hDh_pos), ← ENNReal.ofReal_mul (inv_pos.mpr hDh_pos).le,
            inv_mul_cancel₀ hDh_pos.ne', ENNReal.ofReal_one]))⟩
    have hdiff_eq : |stieltjesPenalty (mixtureDensity v θ) w - stieltjesPenalty (kdeEst h x) w| =
        Dh * |(n : ℝ)⁻¹ * ∑ i : Fin n, (u (x i) - ∫ y, u y ∂gaussianReal (θ i) (sigmaSq σ))| := by
      rw [stieltjesPenalty_mixtureDensity_eq_integral hσ hh θ hw_bv,
        show kdeEst h x = mixtureDensity h x from funext fun t ↦ by
          rw [kdeEst_eq_sum_phiSigma hh, mixtureDensity_apply],
        stieltjesPenalty_mixtureDensity_eq_avg hh x hw_bv]
      simp_rw [show ∀ y, stieltjesPenalty (fun t ↦ phiSigma h (t - y)) w = Dh * u y from
        fun y ↦ by dsimp [u]; rw [mul_inv_cancel_left₀ hDh_pos.ne'], integral_const_mul]
      rw [show (n : ℝ)⁻¹ * ∑ i : Fin n, Dh * ∫ y, u y ∂gaussianReal (θ i) (sigmaSq σ) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, Dh * u (x i) = -(Dh * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              (u (x i) - ∫ y, u y ∂gaussianReal (θ i) (sigmaSq σ)))) by
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring,
        abs_neg, abs_mul, abs_of_pos hDh_pos]
    change |stieltjesPenalty (mixtureDensity v θ) w - stieltjesPenalty (kdeEst h x) w| ≤ _
    rw [hdiff_eq]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_unitBVClass_emp hn _ x) ⟨u, hu_mem, rfl⟩) hDh_pos.le
  refine ⟨hF_meas, ((memLp_sup'_abs_sub hn θ hlaw).add (memLp_const _)).add (memLp_const _),
    hU_mem2, fun ω ↦ ?_⟩
  let x : Fin n → ℝ := fun i ↦ X i ω
  have hlam_le : lambdaBound hn b x ≤ 2 * (M ω + C_n + b) := by
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty' hn) x
    obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty' hn) x
    change sampleMax hn x = x i₁ at hi₁; change sampleMin hn x = x i₂ at hi₂
    dsimp only [x, M] at *; rw [lambdaBound_def, hi₁, hi₂]
    linarith [abs_le.mp (hθ i₁), abs_le.mp (hθ i₂),
      abs_le.mp (Finset.le_sup' (fun i ↦ |X i ω - θ i|) (Finset.mem_univ i₁)),
      abs_le.mp (Finset.le_sup' (fun i ↦ |X i ω - θ i|) (Finset.mem_univ i₂))]
  refine ⟨Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _), ?_⟩
  change F x ≤ _; rw [show F x = lambdaBound hn b x * H x from
    classC0_penalty_err_sup_eq hσ hh hn hb θ x]
  have h0_nn : 0 ≤ 2 * (M ω + C_n + b) := by
    dsimp [M]; linarith [abs_nonneg (X ⟨0, hn⟩ ω - θ ⟨0, hn⟩), abs_nonneg (θ ⟨0, hn⟩),
      hθ ⟨0, hn⟩, Finset.le_sup' (fun i ↦ |X i ω - θ i|) (Finset.mem_univ ⟨0, hn⟩)]
  exact (mul_le_mul hlam_le (hH_le x)
    (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) h0_nn).trans_eq (by ring)

/-- Integrability of the `classC0` random penalty supremum under independent Gaussian sampling. -/
theorem integrable_sup_classC0_penalty_err {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    Integrable (fun ω ↦ sSup ((fun d ↦
      |stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d -
        stieltjesPenalty (kdeEst h (fun i ↦ X i ω)) d|) ''
      classC0 hn b (fun i ↦ X i ω))) P := by
  let C_n := Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ |θ i|)
  obtain ⟨hF_meas, hMC_mem2, hU_mem2, hbd⟩ := classC0_penalty_err_envelope hσ hh hn hb (C_n := C_n)
    θ (fun i ↦ Finset.le_sup' (fun j ↦ |θ j|) (Finset.mem_univ i)) hindep hlaw
  refine ((hMC_mem2.integrable_mul hU_mem2).const_mul (2 * (2 * (√(2 * π * h ^ 2))⁻¹))).mono'
    (hF_meas.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hbd ω).1]; simpa [mul_assoc] using (hbd ω).2

private lemma integral_mul_le_sqrt_mul_sqrt_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P ≤ √(∫ ω, (f ω) ^ 2 ∂P) * √(∫ ω, (g ω) ^ 2 ∂P) := by
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ hf_nn) (ae_of_all _ hg_nn) (by simpa using hf) (by simpa using hg)

/-- $L^1$ random penalty estimation bound on `classC0` (`supplement.tex:802-873`):
for `0 < σ`, `0 < h`, `0 < n`, `0 ≤ b`, `|θ i| ≤ C_n`, and `X_i ~ N(θ_i, σ^2)` independent,
the expected supremum over `d ∈ classC0 hn b X` of
`|stieltjesPenalty (mixtureDensity √(σ^2 + h^2) θ) d - stieltjesPenalty (kdeEst h X) d|`
is bounded by `560 * (h * √n)⁻¹ * (C_n + b + σ * √(Real.log (2 * n)))`. -/
theorem integral_sup_classC0_penalty_err_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) {b C_n : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, sSup ((fun d ↦
      |stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d -
        stieltjesPenalty (kdeEst h (fun i ↦ X i ω)) d|) ''
      classC0 hn b (fun i ↦ X i ω)) ∂P ≤
      560 * (h * √(n : ℝ))⁻¹ * (C_n + b + σ * √(Real.log (2 * (n : ℝ)))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨_, _, hU_mem2, hbd⟩ := classC0_penalty_err_envelope hσ hh hn hb θ hθ hindep hlaw
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ |X i ω - θ i|)
  let U : Ω → ℝ := fun ω ↦ sSup ((fun u : ℝ → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n,
    (u (X i ω) - ∫ y, u y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)
  have hM_mem2 : MemLp M 2 P := memLp_sup'_abs_sub hn θ hlaw
  have hM_nn (ω) : 0 ≤ M ω :=
    (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |X i ω - θ i|) (Finset.mem_univ ⟨0, hn⟩))
  have hU_nn (ω) : 0 ≤ U ω := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  let Dh := 2 * (√(2 * π * h ^ 2))⁻¹
  have hMU : Integrable (fun ω ↦ M ω * U ω) P := hM_mem2.integrable_mul hU_mem2
  have hCU : Integrable (fun ω ↦ (C_n + b) * U ω) P := (hU_mem2.integrable one_le_two).const_mul _
  have hRHS : Integrable (fun ω ↦ 2 * Dh * (M ω * U ω + (C_n + b) * U ω)) P :=
    (hMU.add hCU).const_mul (2 * Dh)
  have hmono : ∫ ω, sSup ((fun d ↦ |stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d -
        stieltjesPenalty (kdeEst h (fun i ↦ X i ω)) d|) '' classC0 hn b (fun i ↦ X i ω)) ∂P ≤
      2 * Dh * (∫ ω, M ω * U ω ∂P + (C_n + b) * ∫ ω, U ω ∂P) := by
    refine (integral_mono (integrable_sup_classC0_penalty_err hσ hh hn hb θ hindep hlaw) hRHS
      (fun ω ↦ (hbd ω).2.trans_eq (by dsimp only [M, U, Dh]; ring))).trans_eq ?_
    rw [integral_const_mul, integral_add hMU hCU, integral_const_mul]
  have hcs_1 : ∫ ω, U ω ∂P ≤ √(∫ ω, (U ω) ^ 2 ∂P) := by
    simpa only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one] using
      integral_mul_le_sqrt_mul_sqrt_of_nonneg (fun _ ↦ zero_le_one) hU_nn (memLp_const 1) hU_mem2
  have hM_sqrt : √(∫ ω, (M ω) ^ 2 ∂P) ≤ 2 * σ * √(Real.log (2 * (n : ℝ))) := by
    have h2sq : 2 * √(Real.log (n : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
      nlinarith [sq_nonneg (√(Real.log (n : ℝ)) - 1),
        Real.sq_sqrt (Real.log_nonneg (Nat.one_le_cast.mpr hn))]
    have hM2_le : ∫ ω, (M ω) ^ 2 ∂P ≤ (2 * σ) ^ 2 * Real.log (2 * (n : ℝ)) := by
      rw [show (fun ω ↦ (M ω) ^ 2) = fun ω ↦ Finset.univ.sup' (fin_univ_nonempty' hn)
        (fun i ↦ (X i ω - θ i) ^ 2) from funext fun ω ↦ sup'_abs_sub_sq_eq hn θ _]
      exact (integral_sup'_sq_sub_le hσ.le hn θ hlaw).trans ((mul_le_mul_of_nonneg_left
        (by rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hn).ne']
            linarith [Real.log_two_gt_d9, h2sq, Real.log_nonneg (Nat.one_le_cast.mpr hn)] :
          _ ≤ 4 * Real.log (2 * (n : ℝ))) (sq_nonneg σ)).trans_eq (by ring))
    exact (Real.sqrt_le_sqrt hM2_le).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
  have hU_sqrt : √(∫ ω, (U ω) ^ 2 ∂P) ≤ 140 / √(n : ℝ) :=
    (Real.sqrt_le_sqrt ((integral_sup_unitBVClass_sq_le hn θ hindep hlaw).trans
      (div_le_div_of_nonneg_right (by norm_num : (19528 : ℝ) ≤ 140 ^ 2)
        (Nat.cast_nonneg n)))).trans_eq
      (by rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)])
  have hDh_le : 2 * Dh ≤ 2 * h⁻¹ := by
    have hpi2 : 2 ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
    have hinv : (√(2 * π * h ^ 2))⁻¹ ≤ (2 * h)⁻¹ := inv_anti₀ (by positivity) (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le, mul_comm]
      linarith [mul_le_mul_of_nonneg_left hpi2 hh.le])
    exact ((mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 4)).trans_eq'
      (by dsimp [Dh]; ring)).trans_eq (by field_simp [hh.ne']; norm_num)
  have hCn_nn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn⟩)).trans (hθ ⟨0, hn⟩)
  have hsum_le : ∫ ω, M ω * U ω ∂P + (C_n + b) * ∫ ω, U ω ∂P ≤
      2 * (C_n + b + σ * √(Real.log (2 * (n : ℝ)))) * (140 / √(n : ℝ)) :=
    (by linarith [integral_mul_le_sqrt_mul_sqrt_of_nonneg hM_nn hU_nn hM_mem2 hU_mem2,
        mul_le_mul_of_nonneg_left hcs_1 (by linarith : 0 ≤ C_n + b)] :
      ∫ ω, M ω * U ω ∂P + (C_n + b) * ∫ ω, U ω ∂P ≤
        (√(∫ ω, (M ω) ^ 2 ∂P) + (C_n + b)) * √(∫ ω, (U ω) ^ 2 ∂P)).trans
      (mul_le_mul (by linarith [hM_sqrt, hCn_nn, hb]) hU_sqrt (Real.sqrt_nonneg _) (by positivity))
  exact (hmono.trans (mul_le_mul hDh_le hsum_le
    (add_nonneg (integral_nonneg fun ω ↦ mul_nonneg (hM_nn ω) (hU_nn ω))
      (mul_nonneg (by linarith) (integral_nonneg hU_nn)))
    (by positivity))).trans_eq (by rw [mul_inv]; ring)

end RandomPenaltyError

end Papers.arxiv_2205_00336

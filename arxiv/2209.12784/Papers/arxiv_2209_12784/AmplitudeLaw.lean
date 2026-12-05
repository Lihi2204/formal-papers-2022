module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
   "Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.12784, https://arxiv.org/abs/2209.12784. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
"Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
arXiv:2209.12784 (v1), https://arxiv.org/abs/2209.12784.
Original paper copyright (c) 2022 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Papers.arxiv_2209_12784.FadingSpace
public import Papers.arxiv_2209_12784.SystemModel
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Rice
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Multivariate Rayleigh Joint Channel Amplitude Law (Section II, Eq. (3))

This module bridges the analytic joint channel amplitude PDF `amplitudeJointPdf` of
`SystemModel.lean` (Section II, Eq. (3), `\label{eqn:joint_pdf_mul_rey_org}`) to genuine
probability spaces carrying independent standard circularly symmetric complex Gaussian variates
`h₀, w₁, ..., w_K ~ CN(0, 1)`.

Using the Fubini/Tonelli conditioning on `‖h₀‖^2 ~ Exp(1)` and the TauCeti Rice
(`noncentralChiMeasure 2`) pushforward for each round amplitude `‖h_k‖`, it proves that
`(‖h_1‖, ..., ‖h_K‖)` has joint law `volume.withDensity (ENNReal.ofReal ∘ amplitudeJointPdf)`
(`HasLaw`, `HasPDF`, `pdf`, integrability, and unit total integral `1`).

## Main declarations

* `Papers.«arxiv-2209.12784».amplitudeCondPdf_le_of_nonneg`: uniform-in-`t` completing-the-square
  bound on the conditional amplitude PDF factor.
* `Papers.«arxiv-2209.12784».integrableOn_amplitudeIntegrand`,
  `Papers.«arxiv-2209.12784».amplitudeJointPdf_nonneg`,
  `Papers.«arxiv-2209.12784».measurable_amplitudeJointPdf`: analytic regularity of
  `amplitudeJointPdf`.
* `Papers.«arxiv-2209.12784».map_norm_fadingChannelCoeff_eq_withDensity`,
  `Papers.«arxiv-2209.12784».hasLaw_norm_fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».hasPDF_norm_fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».pdf_norm_fadingChannelCoeff_eq`: Section II, Eq. (3) genuine joint
  amplitude PDF identification.
* `Papers.«arxiv-2209.12784».integrable_amplitudeJointPdf`,
  `Papers.«arxiv-2209.12784».integral_amplitudeJointPdf_eq_one`: unit total integral of
  `amplitudeJointPdf`.

## Source correspondence

* Section II, Eq. (3) (`\label{eqn:joint_pdf_mul_rey_org}`) ↔
  `Papers.«arxiv-2209.12784».map_norm_fadingChannelCoeff_eq_withDensity`,
  `Papers.«arxiv-2209.12784».hasLaw_norm_fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».hasPDF_norm_fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».integral_amplitudeJointPdf_eq_one`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2209_12784

variable {K : ℕ}

/-- Completing-the-square upper bound on `amplitudeCondPdf ρ δ σ t k x_k` uniform in `t ≥ 0`. -/
theorem amplitudeCondPdf_le_of_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) {k : Fin K} (hσ : σ k ≠ 0) {t : ℝ} (ht : 0 ≤ t) (x_k : ℝ) :
    amplitudeCondPdf ρ δ σ t k x_k ≤
      max x_k 0 / ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)) := by
  have h1 : 0 < 1 - ρ ^ (2 * roundDelayExp δ k) :=
    one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
  have hq : 0 ≤ ρ ^ (2 * roundDelayExp δ k) :=
    rpow_two_mul_roundDelayExp_nonneg hρ0 δ k
  have hσ2 : 0 < (σ k) ^ 2 := sq_pos_of_ne_zero hσ
  by_cases hx : 0 < x_k
  · rw [amplitudeCondPdf_of_pos ρ δ σ t k hx, max_eq_left hx.le]
    set c := (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))
    have hc : 0 < c := by positivity
    set u := x_k / Real.sqrt c
    set v := Real.sqrt ((σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t / c)
    have hu0 : 0 ≤ u := by positivity
    have hv0 : 0 ≤ v := Real.sqrt_nonneg _
    have harg_eq :
        x_k * Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)) /
          ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)) =
          2 * (u * v) := by
      have hsqrt_div : Real.sqrt ((σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t / c) =
          Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)) / Real.sqrt c := by
        rw [Real.sqrt_div (by positivity)]
        congr 2
        ring
      dsimp [u, v]
      rw [hsqrt_div]
      have hc2 : (σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2) = c / 2 := by
        dsimp [c]; ring
      rw [hc2]
      have hsqrt_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
      have hc_ne : c ≠ 0 := hc.ne'
      field_simp
      rw [Real.sq_sqrt hc.le]
    have hexp_eq :
        -((x_k ^ 2 + (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t) / c) =
          -(u ^ 2 + v ^ 2) := by
      have hcsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
      have hvsq : v ^ 2 = (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t / c :=
        Real.sq_sqrt (by positivity)
      dsimp [u]
      rw [div_pow, hcsq, hvsq, ← add_div]
    have hbessel : Real.besselI 0 (2 * (u * v)) ≤ Real.exp (2 * (u * v)) := by
      have h2uv : 0 ≤ 2 * (u * v) := mul_nonneg zero_le_two (mul_nonneg hu0 hv0)
      have habs := Real.abs_besselI_zero_le_exp_abs (2 * (u * v))
      rw [abs_of_nonneg h2uv] at habs
      exact (le_abs_self _).trans habs
    have hmul_le : Real.exp (-(u ^ 2 + v ^ 2)) * Real.besselI 0 (2 * (u * v)) ≤ 1 := by
      calc
        Real.exp (-(u ^ 2 + v ^ 2)) * Real.besselI 0 (2 * (u * v))
          ≤ Real.exp (-(u ^ 2 + v ^ 2)) * Real.exp (2 * (u * v)) :=
            mul_le_mul_of_nonneg_left hbessel (Real.exp_nonneg _)
        _ = Real.exp (-((u - v) ^ 2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u - v)])
        _ = 1 := Real.exp_zero
    have hpref0 : 0 ≤ x_k / ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)) := by
      positivity
    rw [mul_assoc]
    refine mul_le_of_le_one_right hpref0 ?_
    calc
      Real.exp (-((x_k ^ 2 + (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t) / c)) *
          Real.besselI 0
            (x_k * Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)) /
              ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)))
        = Real.exp (-(u ^ 2 + v ^ 2)) * Real.besselI 0 (2 * (u * v)) := by
            rw [hexp_eq, harg_eq]
      _ ≤ 1 := hmul_le
  · rw [amplitudeCondPdf_of_nonpos ρ δ σ t k (not_lt.mp hx), max_eq_right (not_lt.mp hx),
      zero_div]

/-- Joint measurability of `(t, x_k) ↦ amplitudeCondPdf ρ δ σ t k x_k`. -/
@[fun_prop]
theorem measurable_amplitudeCondPdf_uncurry (ρ δ : ℝ) (σ : Fin K → ℝ) (k : Fin K) :
    Measurable (fun p : ℝ × ℝ ↦ amplitudeCondPdf ρ δ σ p.1 k p.2) := by
  have h : (fun p : ℝ × ℝ ↦ amplitudeCondPdf ρ δ σ p.1 k p.2) = fun p : ℝ × ℝ ↦
      if 0 < p.2 then
        (p.2 / ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2))) *
          Real.exp (-((p.2 ^ 2 + (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * p.1) /
            ((σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
          Real.besselI 0
            (p.2 * Real.sqrt (p.1 * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)) /
              ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)))
      else 0 := by
    ext p
    rw [amplitudeCondPdf_def]
  rw [h]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  have ha : Measurable (fun p : ℝ × ℝ ↦
      (p.2 / ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2))) *
        Real.exp (-((p.2 ^ 2 + (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * p.1) /
          ((σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))))) := by
    fun_prop
  have hb : Measurable (fun p : ℝ × ℝ ↦ Real.besselI 0
      (p.2 * Real.sqrt (p.1 * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)) /
        ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)))) :=
    Real.measurable_besselI.comp (measurable_const.prodMk (by fun_prop))
  exact ha.mul hb

/-- Integrability of the Eq. (3) amplitude integrand on `t ∈ (0, ∞)` for every `x : Fin K → ℝ`. -/
theorem integrableOn_amplitudeIntegrand {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (hσ : ∀ k, σ k ≠ 0) (x : Fin K → ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k))
      (Set.Ioi (0 : ℝ)) := by
  let C : ℝ := ∏ k : Fin K,
    (max (x k) 0 / ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)))
  have hexp : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Set.Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
    have h1 := Integrable.const_mul h0 C
    simpa [IntegrableOn, neg_one_mul] using h1
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    refine (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-t)).mul ?_
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_amplitudeCondPdf_uncurry ρ δ σ k).comp (measurable_id.prodMk measurable_const)
  refine hexp.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have hnonneg : 0 ≤ Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k) :=
    mul_nonneg (Real.exp_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ amplitudeCondPdf_nonneg hρ0 hρ1 hδ σ t k (x k))
  rw [Real.norm_of_nonneg hnonneg, mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  refine Finset.prod_le_prod₀ (fun k _ ↦ amplitudeCondPdf_nonneg hρ0 hρ1 hδ σ t k (x k))
    fun k _ ↦ amplitudeCondPdf_le_of_nonneg hρ0 hρ1 hδ σ (hσ k) ht0 (x k)

/-- Nonnegativity of the joint amplitude PDF `amplitudeJointPdf ρ δ σ x`. -/
theorem amplitudeJointPdf_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (x : Fin K → ℝ) :
    0 ≤ amplitudeJointPdf ρ δ σ x := by
  rw [amplitudeJointPdf_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    mul_nonneg (Real.exp_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ amplitudeCondPdf_nonneg hρ0 hρ1 hδ σ t k (x k))

/-- Measurability of the joint amplitude PDF `amplitudeJointPdf ρ δ σ`. -/
@[fun_prop]
theorem measurable_amplitudeJointPdf (ρ δ : ℝ) (σ : Fin K → ℝ) :
    Measurable (amplitudeJointPdf ρ δ σ) := by
  have hdef : amplitudeJointPdf ρ δ σ = fun x ↦ ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k) := by
    ext x
    exact amplitudeJointPdf_def ρ δ σ x
  rw [hdef]
  have hm : StronglyMeasurable (Function.uncurry fun (t : ℝ) (x : Fin K → ℝ) ↦
      Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k)) := by
    refine Measurable.stronglyMeasurable ?_
    refine (by fun_prop : Measurable fun p : ℝ × (Fin K → ℝ) ↦ Real.exp (-p.1)).mul ?_
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_amplitudeCondPdf_uncurry ρ δ σ k).comp
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  exact hm.integral_prod_left.measurable

/-- Pointwise `ENNReal.ofReal` integral representation of `amplitudeJointPdf`. -/
theorem ofReal_amplitudeJointPdf_eq_lintegral {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) (σ : Fin K → ℝ) (hσ : ∀ k, σ k ≠ 0) (x : Fin K → ℝ) :
    ENNReal.ofReal (amplitudeJointPdf ρ δ σ x) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k)) := by
  have hint := integrableOn_amplitudeIntegrand hρ0 hρ1 hδ σ hσ x
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k) :=
    ae_of_all _ fun t ↦ mul_nonneg (Real.exp_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ amplitudeCondPdf_nonneg hρ0 hρ1 hδ σ t k (x k))
  rw [amplitudeJointPdf_def]
  exact ofReal_integral_eq_lintegral_ofReal hint hnn

private lemma map_norm_fadingChannelCoeff_coord_eq {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) (σ : Fin K → ℝ) {k : Fin K} (hσ : σ k ≠ 0) (h₀ : ℂ) :
    stdComplexGaussianMeasure.map
        (fun w_k : ℂ ↦ ‖fadingChannelCoeff ρ δ σ h₀ (fun _ ↦ w_k) k‖) =
      volume.withDensity
        (fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ (‖h₀‖ ^ 2) k x_k)) := by
  set b : ℝ := Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) * σ k
  set L₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (b : ℂ)
  set c₁ : Fin 1 → ℂ := fun _ ↦ ((ρ ^ roundDelayExp δ k * σ k : ℝ) : ℂ) * h₀
  have h1 : 0 < 1 - ρ ^ (2 * roundDelayExp δ k) :=
    one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
  have hq : 0 ≤ ρ ^ (2 * roundDelayExp δ k) := rpow_two_mul_roundDelayExp_nonneg hρ0 δ k
  have hσ2 : 0 < (σ k) ^ 2 := sq_pos_of_ne_zero hσ
  have hb_sq : b ^ 2 = (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt h1.le]
    ring
  have hcov : L₁ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * L₁ᴴ =
      Matrix.of fun _ _ ↦ ((b ^ 2 : ℝ) : ℂ) := by
    ext i j
    simp [L₁, Matrix.mul_apply, Matrix.conjTranspose_apply, sq]
  have hcov_psd : (L₁ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * L₁ᴴ).PosSemidef :=
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same L₁
  have hcov_pos : 0 < ((L₁ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * L₁ᴴ) 0 0).re := by
    rw [hcov]
    simp only [Matrix.of_apply, Complex.ofReal_re, hb_sq]
    positivity
  have hm_lhs : Continuous (fun w_k : ℂ ↦ ‖fadingChannelCoeff ρ δ σ h₀ (fun _ ↦ w_k) k‖) := by
    have heq : (fun w_k : ℂ ↦ ‖fadingChannelCoeff ρ δ σ h₀ (fun _ ↦ w_k) k‖) =
        fun w_k : ℂ ↦ ‖((ρ ^ roundDelayExp δ k * σ k : ℝ) : ℂ) * h₀ +
          ((Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) * σ k : ℝ) : ℂ) * w_k‖ := by
      ext w_k; rw [fadingChannelCoeff_def]
    rw [heq]
    fun_prop
  have hmap1 :
      stdComplexGaussianMeasure.map
          (fun w_k : ℂ ↦ ‖fadingChannelCoeff ρ δ σ h₀ (fun _ ↦ w_k) k‖) =
        ((properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun z ↦ L₁ *ᵥ z + c₁)).map
          (fun z ↦ ‖z 0‖) := by
    rw [stdComplexGaussianMeasure_def, Measure.map_map hm_lhs.measurable (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext z
    simp only [Function.comp_apply, fadingChannelCoeff_def, Pi.add_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_unique, Fin.default_eq_zero, L₁, Matrix.of_apply, c₁, b]
    ring_nf
  have hrice :
      ((properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun z ↦ L₁ *ᵥ z + c₁)).map
          (fun z ↦ ‖z 0‖) =
        noncentralChiMeasure 2
          (‖c₁ 0‖₊ /
            (Real.sqrt (((L₁ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * L₁ᴴ) 0 0).re / 2)).toNNReal)
          (Real.sqrt (((L₁ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * L₁ᴴ) 0 0).re / 2)) := by
    rw [map_affine_properComplexGaussianMeasure _ Matrix.PosSemidef.one L₁ c₁,
      Matrix.mulVec_zero, zero_add,
      map_norm_eval_properComplexGaussianMeasure _ hcov_psd 0 hcov_pos]
  have hs_eq :
      Real.sqrt (((L₁ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * L₁ᴴ) 0 0).re / 2) =
        Real.sqrt ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)) := by
    rw [hcov]
    simp only [Matrix.of_apply, Complex.ofReal_re, hb_sq, mul_div_assoc]
  have hs_pos : 0 < Real.sqrt ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)) := by
    positivity
  have hν_eq :
      ‖c₁ 0‖₊ =
        (Real.sqrt (‖h₀‖ ^ 2 * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k))).toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), coe_nnNorm]
    dsimp [c₁]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, sq_abs, mul_pow]
    have hrpow_sq : ρ ^ roundDelayExp δ k * ρ ^ roundDelayExp δ k =
        ρ ^ (2 * roundDelayExp δ k) := by
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hρ0]
      push_cast
      ring_nf
    calc
      ‖h₀‖ ^ 2 * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)
        = ‖h₀‖ ^ 2 * (σ k) ^ 2 * (ρ ^ roundDelayExp δ k * ρ ^ roundDelayExp δ k) := by
          rw [hrpow_sq]
      _ = ((ρ ^ roundDelayExp δ k) ^ 2 * (σ k) ^ 2) * ‖h₀‖ ^ 2 := by ring
  rw [hmap1, hrice, hs_eq, hν_eq, noncentralChiMeasure_eq_withDensity (by norm_num) hs_pos]
  refine withDensity_congr_ae (ae_of_all _ fun x_k ↦ ?_)
  dsimp only
  rw [noncentralChiPDF_eq_ofReal, ← amplitudeCondPdf_eq_noncentralChiPDFReal_two hρ0 hρ1 hδ σ
    (sq_nonneg ‖h₀‖) k hσ x_k]

private lemma map_norm_fadingChannelCoeff_pi_eq {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) (σ : Fin K → ℝ) (hσ : ∀ k, σ k ≠ 0) (h₀ : ℂ) :
    (Measure.pi fun _ : Fin K ↦ stdComplexGaussianMeasure).map
        (fun w (k : Fin K) ↦ ‖fadingChannelCoeff ρ δ σ h₀ w k‖) =
      volume.withDensity
        (fun x : Fin K → ℝ ↦
          ENNReal.ofReal (∏ k : Fin K, amplitudeCondPdf ρ δ σ (‖h₀‖ ^ 2) k (x k))) := by
  have heq : (fun w (k : Fin K) ↦ ‖fadingChannelCoeff ρ δ σ h₀ w k‖) =
      fun w k ↦ ‖fadingChannelCoeff ρ δ σ h₀ (fun _ ↦ w k) k‖ := by
    ext w k
    simp [fadingChannelCoeff_def]
  have hm : ∀ k : Fin K,
      AEMeasurable (fun w_k : ℂ ↦ ‖fadingChannelCoeff ρ δ σ h₀ (fun _ ↦ w_k) k‖)
        stdComplexGaussianMeasure := fun k ↦ by
    have hc : Continuous (fun w_k : ℂ ↦ ‖fadingChannelCoeff ρ δ σ h₀ (fun _ ↦ w_k) k‖) := by
      have h : (fun w_k : ℂ ↦ ‖fadingChannelCoeff ρ δ σ h₀ (fun _ ↦ w_k) k‖) =
          fun w_k : ℂ ↦ ‖((ρ ^ roundDelayExp δ k * σ k : ℝ) : ℂ) * h₀ +
            ((Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) * σ k : ℝ) : ℂ) * w_k‖ := by
        ext w_k
        rw [fadingChannelCoeff_def]
      rw [h]
      fun_prop
    exact hc.measurable.aemeasurable
  have hcoord : ∀ k : Fin K,
      stdComplexGaussianMeasure.map
          (fun w_k : ℂ ↦ ‖fadingChannelCoeff ρ δ σ h₀ (fun _ ↦ w_k) k‖) =
        volume.withDensity
          (fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ (‖h₀‖ ^ 2) k x_k)) :=
    fun k ↦ map_norm_fadingChannelCoeff_coord_eq hρ0 hρ1 hδ σ (hσ k) h₀
  have hprob : ∀ k : Fin K,
      IsProbabilityMeasure
        (volume.withDensity
          fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ (‖h₀‖ ^ 2) k x_k)) :=
    fun k ↦ by
      rw [← hcoord k]
      exact (Measure.isProbabilityMeasure_map_iff (hm k)).mpr inferInstance
  have hsf : ∀ k : Fin K,
      SigmaFinite
        (volume.withDensity
          fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ (‖h₀‖ ^ 2) k x_k)) :=
    fun k ↦ inferInstance
  rw [heq, Measure.pi_map_pi hm]
  simp_rw [hcoord]
  rw [TauCeti.pi_withDensity (μ := fun _ : Fin K ↦ (volume : Measure ℝ))
    (f := fun k (x_k : ℝ) ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ (‖h₀‖ ^ 2) k x_k))
    fun k ↦ ((measurable_amplitudeCondPdf_uncurry ρ δ σ k).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦
    amplitudeCondPdf_nonneg hρ0 hρ1 hδ σ (‖h₀‖ ^ 2) k (x k)).symm

/-- Measurability of the channel amplitude map `(h₀, w) ↦ (k ↦ ‖h_k‖)`. -/
theorem measurable_norm_fadingChannelCoeff (ρ δ : ℝ) (σ : Fin K → ℝ) :
    Measurable (fun p : ℂ × (Fin K → ℂ) ↦ fun k : Fin K ↦
      ‖fadingChannelCoeff ρ δ σ p.1 p.2 k‖) := by
  refine Measurable.of_eval fun k ↦ ?_
  have hc : (fun p : ℂ × (Fin K → ℂ) ↦ ‖fadingChannelCoeff ρ δ σ p.1 p.2 k‖) =
      fun p : ℂ × (Fin K → ℂ) ↦ ‖((ρ ^ roundDelayExp δ k * σ k : ℝ) : ℂ) * p.1 +
        ((Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) * σ k : ℝ) : ℂ) * p.2 k‖ := by
    ext p
    rw [fadingChannelCoeff_def]
  rw [hc]
  fun_prop

/-- On the canonical probability space, `(‖h_1‖, ..., ‖h_K‖)` has density
`ENNReal.ofReal ∘ amplitudeJointPdf ρ δ σ` against Lebesgue measure `volume` on `Fin K → ℝ`
(Section II, Eq. (3), `\label{eqn:joint_pdf_mul_rey_org}`). -/
theorem map_norm_fadingChannelCoeff_eq_withDensity {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) (σ : Fin K → ℝ) (hσ : ∀ k, σ k ≠ 0) :
    (canonicalFadingMeasure K).map
        (fun p : ℂ × (Fin K → ℂ) ↦ fun k : Fin K ↦ ‖fadingChannelCoeff ρ δ σ p.1 p.2 k‖) =
      volume.withDensity (fun x : Fin K → ℝ ↦ ENNReal.ofReal (amplitudeJointPdf ρ δ σ x)) := by
  let Φ : ℂ × (Fin K → ℂ) → (Fin K → ℝ) := fun p k ↦ ‖fadingChannelCoeff ρ δ σ p.1 p.2 k‖
  have hΦ_meas : Measurable Φ := measurable_norm_fadingChannelCoeff ρ δ σ
  ext A hA
  rw [Measure.map_apply hΦ_meas hA, canonicalFadingMeasure_def,
    Measure.prod_apply (hΦ_meas hA), withDensity_apply _ hA]
  have hstep1 : ∀ h₀ : ℂ,
      (Measure.pi fun _ : Fin K ↦ stdComplexGaussianMeasure) (Prod.mk h₀ ⁻¹' (Φ ⁻¹' A)) =
        ∫⁻ x in A,
          ENNReal.ofReal (∏ k : Fin K, amplitudeCondPdf ρ δ σ (‖h₀‖ ^ 2) k (x k)) ∂volume := by
    intro h₀
    let Φ₀ : (Fin K → ℂ) → (Fin K → ℝ) := fun w k ↦ ‖fadingChannelCoeff ρ δ σ h₀ w k‖
    have hΦ₀_meas : Measurable Φ₀ := by
      change Measurable fun w ↦ Φ (h₀, w)
      exact hΦ_meas.comp (measurable_const.prodMk measurable_id)
    have hpre : Prod.mk h₀ ⁻¹' (Φ ⁻¹' A) = Φ₀ ⁻¹' A := rfl
    rw [hpre, ← Measure.map_apply hΦ₀_meas hA, map_norm_fadingChannelCoeff_pi_eq hρ0 hρ1 hδ σ hσ h₀,
      withDensity_apply _ hA]
  simp_rw [hstep1]
  let G : ℝ → ℝ≥0∞ := fun t ↦
    ∫⁻ x in A, ENNReal.ofReal (∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k)) ∂volume
  have hG_meas : Measurable G := by
    refine Measurable.lintegral_prod_right ?_
    exact (Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_amplitudeCondPdf_uncurry ρ δ σ k).comp
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))).ennreal_ofReal
  have hcomp_t :
      (∫⁻ h₀ : ℂ, G (‖h₀‖ ^ 2) ∂stdComplexGaussianMeasure) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-t)) * G t ∂volume := by
    have hm_exp : AEMeasurable (exponentialPDF 1) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (measurable_exponentialPDFReal 1).ennreal_ofReal.aemeasurable
    rw [← lintegral_map hG_meas (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).measurable,
      map_norm_sq_stdComplexGaussianMeasure, expMeasure_eq_withDensity_restrict_Ioi,
      lintegral_withDensity_eq_lintegral_mul₀ hm_exp hG_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [Pi.mul_apply, exponentialPDF_eq, (mem_Ioi.mp ht).le, mul_comm]
  change (∫⁻ h₀ : ℂ, G (‖h₀‖ ^ 2) ∂stdComplexGaussianMeasure) = _
  rw [hcomp_t]
  have hswap_lhs :
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * G t ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x in A,
          ENNReal.ofReal (Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k))
            ∂volume ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [G]
    rw [← lintegral_const_mul _ (by fun_prop : Measurable fun x : Fin K → ℝ ↦
      ENNReal.ofReal (∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k)))]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hjoint_meas : Measurable (fun p : ℝ × (Fin K → ℝ) ↦
      ENNReal.ofReal (Real.exp (-p.1) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ p.1 k (p.2 k))) := by
    have hrexp : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ Real.exp (-p.1)) := by fun_prop
    refine Measurable.ennreal_ofReal (hrexp.mul ?_)
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_amplitudeCondPdf_uncurry ρ δ σ k).comp
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  rw [hswap_lhs, lintegral_lintegral_swap hjoint_meas.aemeasurable]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  exact (ofReal_amplitudeJointPdf_eq_lintegral hρ0 hρ1 hδ σ hσ x).symm

/-- On any probability space carrying jointly independent `h₀, w₁, ..., w_K ~ CN(0, 1)`, the
channel amplitude vector `k ↦ ‖h_k‖` has joint law `volume.withDensity (ofReal ∘ amplitudeJointPdf)`
(Section II, Eq. (3), `\label{eqn:joint_pdf_mul_rey_org}`). -/
theorem hasLaw_norm_fadingChannelCoeff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (hσ : ∀ k, σ k ≠ 0) {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P) :
    HasLaw (fun ω (k : Fin K) ↦ ‖fadingChannelCoeff ρ δ σ (h₀ ω) (w ω) k‖)
      (volume.withDensity fun x : Fin K → ℝ ↦ ENNReal.ofReal (amplitudeJointPdf ρ δ σ x)) P := by
  have hpair := hasLaw_prodMk_of_iIndepFun hh₀ hw hind
  have hmap : HasLaw
      (fun p : ℂ × (Fin K → ℂ) ↦ fun k : Fin K ↦ ‖fadingChannelCoeff ρ δ σ p.1 p.2 k‖)
      (volume.withDensity fun x : Fin K → ℝ ↦ ENNReal.ofReal (amplitudeJointPdf ρ δ σ x))
      (canonicalFadingMeasure K) :=
    HasLaw.mk (measurable_norm_fadingChannelCoeff ρ δ σ).aemeasurable
      (map_norm_fadingChannelCoeff_eq_withDensity hρ0 hρ1 hδ σ hσ)
  exact hmap.comp hpair

/-- The channel amplitude vector `(‖h_1‖, ..., ‖h_K‖)` admits a Lebesgue PDF on `Fin K → ℝ`. -/
theorem hasPDF_norm_fadingChannelCoeff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (hσ : ∀ k, σ k ≠ 0) {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P) :
    HasPDF (fun ω (k : Fin K) ↦ ‖fadingChannelCoeff ρ δ σ (h₀ ω) (w ω) k‖) P volume :=
  hasPDF_of_hasLaw_withDensity (measurable_amplitudeJointPdf ρ δ σ).ennreal_ofReal.aemeasurable
    (hasLaw_norm_fadingChannelCoeff hρ0 hρ1 hδ σ hσ hh₀ hw hind)

/-- The canonical PDF of `(‖h_1‖, ..., ‖h_K‖)` agrees `volume`-a.e. with `amplitudeJointPdf`
(Section II, Eq. (3)). -/
theorem pdf_norm_fadingChannelCoeff_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (hσ : ∀ k, σ k ≠ 0) {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P) :
    pdf (fun ω (k : Fin K) ↦ ‖fadingChannelCoeff ρ δ σ (h₀ ω) (w ω) k‖) P volume =ᵐ[volume]
      fun x : Fin K → ℝ ↦ ENNReal.ofReal (amplitudeJointPdf ρ δ σ x) :=
  pdf_eq_of_hasLaw_withDensity (measurable_amplitudeJointPdf ρ δ σ).ennreal_ofReal.aemeasurable
    (hasLaw_norm_fadingChannelCoeff hρ0 hρ1 hδ σ hσ hh₀ hw hind)

/-- The joint amplitude PDF `amplitudeJointPdf ρ δ σ` is Lebesgue integrable on `Fin K → ℝ`. -/
theorem integrable_amplitudeJointPdf {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (hσ : ∀ k, σ k ≠ 0) :
    Integrable (amplitudeJointPdf ρ δ σ) (volume : Measure (Fin K → ℝ)) := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity fun x : Fin K → ℝ ↦ ENNReal.ofReal (amplitudeJointPdf ρ δ σ x)) := by
    rw [← map_norm_fadingChannelCoeff_eq_withDensity hρ0 hρ1 hδ σ hσ]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_norm_fadingChannelCoeff ρ δ σ).aemeasurable).mpr inferInstance
  exact integrable_of_eq_withDensity rfl (measurable_amplitudeJointPdf ρ δ σ).aemeasurable
    (ae_of_all _ fun x ↦ amplitudeJointPdf_nonneg hρ0 hρ1 hδ σ x)

/-- Total mass of the Eq. (3) joint amplitude PDF `amplitudeJointPdf` equals `1`. -/
theorem integral_amplitudeJointPdf_eq_one {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (hσ : ∀ k, σ k ≠ 0) :
    ∫ x : Fin K → ℝ, amplitudeJointPdf ρ δ σ x = 1 := by
  have hlaw := hasLaw_norm_fadingChannelCoeff hρ0 hρ1 hδ σ hσ
    (hasLaw_fst_canonicalFadingMeasure K) (hasLaw_eval_snd_canonicalFadingMeasure K)
    (iIndepFun_canonicalFadingMeasure K)
  have hprob : IsProbabilityMeasure
      (volume.withDensity fun x : Fin K → ℝ ↦ ENNReal.ofReal (amplitudeJointPdf ρ δ σ x)) :=
    hlaw.isProbabilityMeasure_iff.mp (isProbabilityMeasure_canonicalFadingMeasure K)
  have hmass :
      (volume.withDensity fun x : Fin K → ℝ ↦ ENNReal.ofReal (amplitudeJointPdf ρ δ σ x)).real
        Set.univ = 1 := by
    simp [measureReal_def]
  rw [measureReal_def, withDensity_apply _ MeasurableSet.univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_amplitudeJointPdf hρ0 hρ1 hδ σ hσ).integrableOn
      (ae_of_all _ fun x ↦ amplitudeJointPdf_nonneg hρ0 hρ1 hδ σ x),
    ENNReal.toReal_ofReal (setIntegral_nonneg MeasurableSet.univ
      fun x _ ↦ amplitudeJointPdf_nonneg hρ0 hρ1 hδ σ x),
    setIntegral_univ] at hmass
  exact hmass

end Papers.arxiv_2209_12784

end

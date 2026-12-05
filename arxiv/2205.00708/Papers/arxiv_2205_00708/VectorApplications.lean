module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.KolmogorovGaussian
public import Papers.arxiv_2205_00708.VectorOscillation

import PaperLib.Probability.SteinMethod.CombinatorialCLT.BerryEsseen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Encodable
import Papers.arxiv_2205_00708.PreliminaryBerryEsseen
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Berry–Esseen Bounds for Exchangeable and Isotropic Random Vectors

Formalizes Section 3.1 and Section 12.1 of `arXiv:2205.00708v3`: the one-dimensional Berry–Esseen
bound for linear forms of exchangeable random vectors with the explicit constant `κ₁ = 4320`, its
partial-sum specialization, and its fourth-moment specialization for exchangeable isotropic random
vectors, all proved under standard Lean axioms.

## Main declarations

- `exchangeable_vec_berry_esseen`: Berry–Esseen bound for `∑ i, θ i * X i` of an exchangeable
  random vector with `κ₁ = 4320`.
- `exchangeable_vec_partialSum_berry_esseen`: normalized partial-sum Berry–Esseen bound under
  `|δ₀| ≤ C / n`.
- `isotropic_vec_berry_esseen`: fourth-moment Berry–Esseen bound for exchangeable isotropic random
  vectors.
- `exists_exchangeable_vec_berry_esseen_witness`: concrete nontrivial non-vacuity witness on
  `Fin 4 → Bool` with i.i.d. Rademacher coordinates.

## Source correspondence

- `Tensors-v3.tex`:
  - `\label{subsec3.1}`: Corollary `\label{c3.1}` (`\label{e3.2}`), partial-sum bound
    (`\label{e3.3}`), and `\label{subsubsec3.1.2}` (`\label{e3.6}`).
  - `\label{subsec12.1}`: proof of Corollary `\label{c3.1}` with `κ₁ = 4320`.

## Formalization notes

None.
-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Elementary Cantelli and Gaussian Variance-Comparison Bounds -/

section ElementaryBounds

private lemma inv_sqrt_two_pi_le_two_fifths : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2 / 5 := by
  have hsqrt : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.pi_gt_d2]
  have h := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 2) hsqrt
  linarith [show (5 / 2 : ℝ)⁻¹ = 2 / 5 by norm_num]

private lemma four_le_sqrt_two_pi_exp_one : (4 : ℝ) ≤ Real.sqrt (2 * Real.pi * Real.exp 1) := by
  have hexp8 : (9 / 8 : ℝ) ^ 8 ≤ Real.exp 1 := by
    have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    exact (pow_le_pow_left₀ (by norm_num) h1 8).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  have hpi := Real.pi_gt_d2
  have hnum : (16 : ℝ) ≤ 2 * (3.14 : ℝ) * (9 / 8 : ℝ) ^ 8 := by norm_num
  nlinarith [show (0 : ℝ) ≤ (9 / 8 : ℝ) ^ 8 by positivity]

private lemma cdf_gaussianReal_zero_one_sub_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (cdf (gaussianReal 0 1) b : ℝ) - cdf (gaussianReal 0 1) a ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2 / 2)) * (b - a) := by
  have hderiv : ∀ t, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
    fun t ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
  have hbound : ∀ t ∈ Set.Icc a b,
      ‖deriv (cdf (gaussianReal 0 1)) t‖ ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2 / 2)) := fun t ht ↦ by
    rw [(hderiv t).deriv, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t), gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ ha ht.1 2])) (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbound (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have hmono : (cdf (gaussianReal 0 1) a : ℝ) ≤ cdf (gaussianReal 0 1) b :=
    monotone_cdf (gaussianReal 0 1) hab
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmono),
    abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt

private lemma cdf_gaussianReal_zero_one_cantelli_aux {u : ℝ} (hu : 0 < u) :
    (cdf (gaussianReal 0 1) u : ℝ) - 1 + 1 / (1 + u ^ 2) ≤ 545 / 1000 := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  by_cases h92 : (92 / 100 : ℝ) ≤ u
  · have hinv : 1 / (1 + u ^ 2) ≤ 545 / 1000 := by rw [div_le_iff₀ hden]; nlinarith
    linarith [cdf_le_one (gaussianReal 0 1) u]
  · push Not at h92
    have hΦ0 : (cdf (gaussianReal 0 1) 0 : ℝ) = 1 / 2 :=
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    by_cases h50 : u ≤ 1 / 2
    · have hΦu : (cdf (gaussianReal 0 1) u : ℝ) ≤ 1 / 2 + (2 / 5 : ℝ) * u := by
        have hm := cdf_gaussianReal_zero_one_sub_le_of_le le_rfl hu.le
        rw [hΦ0, zero_pow (by norm_num), zero_div, neg_zero, Real.exp_zero, mul_one,
          sub_zero] at hm
        linarith [mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le_two_fifths hu.le]
      have hpoly : 1 / (1 + u ^ 2) ≤ 1045 / 1000 - (2 / 5 : ℝ) * u := by
        rw [div_le_iff₀ hden]
        by_cases h30 : u ≤ 3 / 10
        · nlinarith [sq_nonneg ((925 / 1000 : ℝ) * u - 1 / 5), sq_nonneg u]
        · push Not at h30; nlinarith [sq_nonneg (u - 3 / 10), sq_nonneg u]
      linarith
    · push Not at h50
      have hΦhalf : (cdf (gaussianReal 0 1) (1 / 2 : ℝ) : ℝ) ≤ 7 / 10 := by
        have hm := cdf_gaussianReal_zero_one_sub_le_of_le le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [hΦ0, zero_pow (by norm_num), zero_div, neg_zero, Real.exp_zero, mul_one,
          sub_zero] at hm
        linarith [inv_sqrt_two_pi_le_two_fifths]
      have hexp8 : Real.exp (-((1 / 2 : ℝ) ^ 2 / 2)) ≤ 8 / 9 := by
        rw [show -((1 / 2 : ℝ) ^ 2 / 2) = -(1 / 8 : ℝ) by norm_num, Real.exp_neg]
        exact (inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 8)
          (by linarith [Real.add_one_le_exp (1 / 8 : ℝ)])).trans_eq (by norm_num)
      have hΦu : (cdf (gaussianReal 0 1) u : ℝ) ≤ 52 / 100 + (36 / 100 : ℝ) * u := by
        have hm := cdf_gaussianReal_zero_one_sub_le_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) h50.le
        have hcoef : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 / 2 : ℝ) ^ 2 / 2)) ≤
            36 / 100 := by
          linarith [mul_le_mul inv_sqrt_two_pi_le_two_fifths hexp8 (Real.exp_pos _).le
            (by norm_num)]
        linarith [mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr h50.le)]
      have hpoly : 1 / (1 + u ^ 2) ≤ 1025 / 1000 - (36 / 100 : ℝ) * u := by
        rw [div_le_iff₀ hden]
        have h1 : 0 ≤ (6938 / 10000 : ℝ) * (u - 1 / 2) ^ 2 +
            (3338 / 10000 : ℝ) * (u - 1 / 2) + 1845 / 100000 := by
          have : 0 ≤ u - 1 / 2 := by linarith
          positivity
        have h2 : 0 ≤ (36 / 100 : ℝ) * u ^ 2 * (92 / 100 - u) := by
          have : 0 ≤ 92 / 100 - u := by linarith
          positivity
        linarith
      linarith

private lemma cantelli_Ici_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hmean : ∫ x, x ∂μ = 0) (hsq : ∫ x, x ^ 2 ∂μ = 1)
    {u : ℝ} (hu : 0 < u) :
    μ.real (Set.Ici u) ≤ 1 / (1 + u ^ 2) := by
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ := h2.integrable_sq
  have hint_12 : Integrable (fun x : ℝ ↦ x ^ 2 + (2 / u) * x) μ :=
    hint_sq.add (hint_id.const_mul (2 / u))
  have hint_shift : Integrable (fun x : ℝ ↦ (x + 1 / u) ^ 2) μ := by
    rw [show (fun x : ℝ ↦ (x + 1 / u) ^ 2) = fun x : ℝ ↦ (x ^ 2 + (2 / u) * x) + (1 / u) ^ 2 from
      funext fun x ↦ by ring]
    exact hint_12.add (integrable_const _)
  have hint_val : ∫ x, (x + 1 / u) ^ 2 ∂μ = 1 + 1 / u ^ 2 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        (by ring : (x + 1 / u) ^ 2 = (x ^ 2 + (2 / u) * x) + (1 / u) ^ 2)),
      integral_add hint_12 (integrable_const _), integral_add hint_sq (hint_id.const_mul (2 / u)),
      integral_const_mul, integral_const, probReal_univ, one_smul, hsq, hmean, mul_zero,
      add_zero, one_div_pow]
  have hmarkov : (u + 1 / u) ^ 2 * μ.real (Set.Ici u) ≤ 1 + 1 / u ^ 2 := by
    rw [← hint_val]
    calc (u + 1 / u) ^ 2 * μ.real (Set.Ici u)
        = ∫ _ in Set.Ici u, (u + 1 / u) ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Set.Ici u, (x + 1 / u) ^ 2 ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
            hint_shift.integrableOn measurableSet_Ici fun x hx ↦
              pow_le_pow_left₀ (by positivity) (by linarith [Set.mem_Ici.mp hx]) 2
      _ ≤ ∫ x, (x + 1 / u) ^ 2 ∂μ :=
          setIntegral_le_integral hint_shift (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hdiv : (1 + 1 / u ^ 2) / (u + 1 / u) ^ 2 = 1 / (1 + u ^ 2) := by
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [hu.ne', h1u]; ring
  exact ((le_div_iff₀' (by positivity : 0 < (u + 1 / u) ^ 2)).mpr hmarkov).trans_eq hdiv

private lemma kolmogorovSmirnovDist_le_cantelli_std {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hmean : ∫ x, x ∂μ = 0) (hsq : ∫ x, x ^ 2 ∂μ = 1) :
    kolmogorovSmirnovDist μ (gaussianReal 0 1) ≤ 545 / 1000 := by
  have hΦ0 : (cdf (gaussianReal 0 1) 0 : ℝ) = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hu : 0 < -x := neg_pos.mpr hx
    let ν : Measure ℝ := μ.map (fun y : ℝ ↦ -y)
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
    have hν2 : MemLp (id : ℝ → ℝ) 2 ν :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_neg.aemeasurable).mpr h2.neg
    have hνmean : ∫ y, y ∂ν = 0 := by
      dsimp only [ν]
      rw [integral_map (f := fun y : ℝ ↦ y) measurable_neg.aemeasurable aestronglyMeasurable_id,
        integral_neg, hmean, neg_zero]
    have hνsq : ∫ y, y ^ 2 ∂ν = 1 := by
      dsimp only [ν]
      rw [integral_map (f := fun y : ℝ ↦ y ^ 2) measurable_neg.aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable]
      simpa only [neg_sq] using hsq
    have hcdf_eq : (cdf μ x : ℝ) = ν.real (Set.Ici (-x)) := by
      rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Ici]
      congr 1; ext y; simp
    have hcdf_le : (cdf μ x : ℝ) ≤ 1 / (1 + (-x) ^ 2) :=
      hcdf_eq ▸ cantelli_Ici_le hν2 hνmean hνsq hu
    have hΦneg := TauCeti.Probability.cdf_gaussianReal_zero_one_neg x
    have hΦ_le : (cdf (gaussianReal 0 1) x : ℝ) ≤ 1 / 2 :=
      hΦ0 ▸ monotone_cdf (gaussianReal 0 1) hx.le
    rw [abs_sub_le_iff]
    exact ⟨by linarith [cdf_gaussianReal_zero_one_cantelli_aux hu], by linarith [cdf_nonneg μ x]⟩
  · rw [hΦ0, abs_sub_le_iff]
    exact ⟨by linarith [cdf_le_one μ 0], by linarith [cdf_nonneg μ 0]⟩
  · have hIoi : μ.real (Set.Ioi x) = 1 - cdf μ x := by
      rw [cdf_eq_real, show Set.Ioi x = (Set.Iic x)ᶜ from Set.compl_Iic.symm,
        probReal_compl_eq_one_sub measurableSet_Iic]
    have htail : 1 - (cdf μ x : ℝ) ≤ 1 / (1 + x ^ 2) :=
      hIoi ▸ (measureReal_mono Set.Ioi_subset_Ici_self).trans (cantelli_Ici_le h2 hmean hsq hx)
    have hΦ_ge : (1 / 2 : ℝ) ≤ cdf (gaussianReal 0 1) x :=
      hΦ0 ▸ monotone_cdf (gaussianReal 0 1) hx.le
    rw [abs_sub_le_iff]
    exact ⟨by linarith [cdf_le_one μ x], by linarith [cdf_gaussianReal_zero_one_cantelli_aux hx]⟩

private lemma kolmogorovSmirnovDist_le_cantelli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY2 : MemLp Y 2 P) (hmean : ∫ ω, Y ω ∂P = 0) :
    kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 ⟨variance Y P, variance_nonneg Y P⟩) ≤
      545 / 1000 := by
  let vY : ℝ≥0 := ⟨variance Y P, variance_nonneg Y P⟩
  change kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 vY) ≤ 545 / 1000
  have hYaem : AEMeasurable Y P := hY2.aestronglyMeasurable.aemeasurable
  have hvar_eq : variance Y P = ∫ ω, Y ω ^ 2 ∂P := by
    rw [variance_eq_integral hYaem, hmean]; simp
  rcases eq_or_lt_of_le (variance_nonneg Y P) with hv0 | hv_pos
  · have hae_sq : (fun ω ↦ Y ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hY2.integrable_sq).mp (by linarith)
    have hae_Y : Y =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_sq] with ω hω; exact sq_eq_zero_iff.mp hω
    have hmap : P.map Y = Measure.dirac 0 := by
      rw [Measure.map_congr hae_Y, Measure.map_const, measure_univ, one_smul]
    have hv_zero : vY = 0 := NNReal.eq hv0.symm
    rw [hmap, hv_zero, gaussianReal_zero_var, kolmogorovSmirnovDist_self]; norm_num
  · set σ : ℝ := Real.sqrt (variance Y P)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    let Z : Ω → ℝ := fun ω ↦ σ⁻¹ * Y ω
    have hZ2 : MemLp Z 2 P := hY2.const_mul σ⁻¹
    have hZaem : AEMeasurable Z P := hZ2.aestronglyMeasurable.aemeasurable
    have : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZaem).mpr inferInstance
    have hid2 : MemLp (id : ℝ → ℝ) 2 (P.map Z) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hZaem).mpr hZ2
    have hZmean : ∫ x, x ∂(P.map Z) = 0 := by
      rw [integral_map (f := fun x : ℝ ↦ x) hZaem aestronglyMeasurable_id]
      change ∫ ω, σ⁻¹ * Y ω ∂P = 0; rw [integral_const_mul, hmean, mul_zero]
    have hZsq : ∫ x, x ^ 2 ∂(P.map Z) = 1 := by
      rw [integral_map (f := fun x : ℝ ↦ x ^ 2) hZaem
        (measurable_id.pow_const 2).aestronglyMeasurable]
      change ∫ ω, (σ⁻¹ * Y ω) ^ 2 ∂P = 1
      simp_rw [mul_pow]; rw [integral_const_mul, ← hvar_eq, inv_pow, Real.sq_sqrt hv_pos.le,
        inv_mul_cancel₀ hv_pos.ne']
    have hmapY : P.map Y = (P.map Z).map (fun x : ℝ ↦ σ * x + 0) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZaem]
      congr 1; funext ω; dsimp only [Function.comp_apply, Z]
      rw [add_zero, mul_inv_cancel_left₀ hσ_pos.ne']
    have hgauss : gaussianReal 0 vY = (gaussianReal 0 1).map (fun x : ℝ ↦ σ * x + 0) := by
      rw [show (fun x : ℝ ↦ σ * x + 0) = fun x : ℝ ↦ σ * x from funext fun _ ↦ add_zero _,
        gaussianReal_map_const_mul, mul_zero]
      congr 1; apply NNReal.eq; change variance Y P = σ ^ 2 * 1
      rw [mul_one, Real.sq_sqrt hv_pos.le]
    rw [hmapY, hgauss, kolmogorovSmirnovDist_map_affine (P.map Z) (gaussianReal 0 1) hσ_pos 0]
    exact kolmogorovSmirnovDist_le_cantelli_std hid2 hZmean hZsq

private lemma kolmogorovSmirnovDist_gaussianReal_zero_one_var_scale_le {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 ⟨r, hr0⟩) ≤ (2 / 3 : ℝ) * (1 - r) := by
  let vr : ℝ≥0 := ⟨r, hr0⟩
  change kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 vr) ≤ (2 / 3 : ℝ) * (1 - r)
  have hΦ0 : (cdf (gaussianReal 0 1) 0 : ℝ) = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  by_cases hr4 : r ≤ 1 / 4
  · rw [kolmogorovSmirnovDist_le_iff]; intro x
    have h12 : (1 / 2 : ℝ) ≤ (2 / 3 : ℝ) * (1 - r) := by linarith
    by_cases hr_pos : 0 < r
    · have hvr : vr ≠ 0 := NNReal.coe_ne_zero.mp hr_pos.ne'
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hvr x, sub_zero,
        show (vr : ℝ) = r from rfl]
      rcases le_total x 0 with hx | hx
      · have h1 := hΦ0 ▸ monotone_cdf (gaussianReal 0 1) hx
        have h2 := hΦ0 ▸ monotone_cdf (gaussianReal 0 1)
          (div_nonpos_of_nonpos_of_nonneg hx (Real.sqrt_nonneg r))
        exact (abs_sub_le_iff.mpr ⟨by linarith [cdf_nonneg (gaussianReal 0 1) (x / Real.sqrt r)],
          by linarith [cdf_nonneg (gaussianReal 0 1) x]⟩).trans h12
      · have h1 := hΦ0 ▸ monotone_cdf (gaussianReal 0 1) hx
        have h2 := hΦ0 ▸ monotone_cdf (gaussianReal 0 1) (div_nonneg hx (Real.sqrt_nonneg r))
        exact (abs_sub_le_iff.mpr ⟨by linarith [cdf_le_one (gaussianReal 0 1) x],
          by linarith [cdf_le_one (gaussianReal 0 1) (x / Real.sqrt r)]⟩).trans h12
    · have hvr0 : vr = 0 := NNReal.eq (le_antisymm (not_lt.mp hr_pos) hr0)
      rw [hvr0, TauCeti.Probability.cdf_gaussianReal_zero]; split_ifs with hx
      · have h1 := hΦ0 ▸ monotone_cdf (gaussianReal 0 1) hx
        exact (abs_sub_le_iff.mpr ⟨by linarith [cdf_le_one (gaussianReal 0 1) x],
          by linarith⟩).trans h12
      · have h1 := hΦ0 ▸ monotone_cdf (gaussianReal 0 1) (le_of_not_ge hx)
        exact (abs_sub_le_iff.mpr ⟨by linarith,
          by linarith [cdf_nonneg (gaussianReal 0 1) x]⟩).trans h12
  · push Not at hr4
    set s : ℝ := Real.sqrt r
    have hs_half : (1 / 2 : ℝ) < s := by
      have hsq : (1 / 2 : ℝ) ^ 2 < s ^ 2 := by rw [Real.sq_sqrt hr0]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg r) hsq
    have hs_pos : 0 < s := by linarith
    have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hr1
    have hs_sq : s ^ 2 = r := Real.sq_sqrt hr0
    have hvr : vr ≠ 0 := NNReal.coe_ne_zero.mp (show (vr : ℝ) ≠ 0 by change r ≠ 0; linarith)
    have h_nonneg : ∀ x : ℝ, 0 ≤ x →
        |(cdf (gaussianReal 0 1) x : ℝ) - cdf (gaussianReal 0 1) (x / s)| ≤
          (2 / 3 : ℝ) * (1 - r) := fun x hx ↦ by
      have hx_le : x ≤ x / s := le_div_self hx hs_pos hs1
      have hcdf_le : (cdf (gaussianReal 0 1) x : ℝ) ≤ cdf (gaussianReal 0 1) (x / s) :=
        monotone_cdf (gaussianReal 0 1) hx_le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcdf_le)]
      have hm := cdf_gaussianReal_zero_one_sub_le_of_le hx hx_le
      have hsub : x / s - x = ((1 - r) / (s * (1 + s))) * x := by
        have h1s : 1 + s ≠ 0 := by linarith
        field_simp [hs_pos.ne', h1s]; nlinarith [hs_sq]
      have hxexp : x * Real.exp (-(x ^ 2 / 2)) ≤ 2 / 3 := by
        have hsq_le : x ^ 2 ≤ Real.exp (x ^ 2 - 1) := by linarith [Real.add_one_le_exp (x ^ 2 - 1)]
        have hsq2 : (x * Real.exp (-(x ^ 2 / 2))) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
            show (2 : ℕ) * -(x ^ 2 / 2) = -x ^ 2 by push_cast; ring,
            show (2 : ℕ) * -(1 / 2 : ℝ) = -1 by push_cast; ring]
          exact (mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le).trans_eq
            (by rw [← Real.exp_add]; congr 1; ring)
        have h1 : x * Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (-(1 / 2 : ℝ)) :=
          le_of_sq_le_sq hsq2 (Real.exp_pos _).le
        have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
          rw [Real.exp_neg]
          exact (inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2)
            (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])).trans_eq (by norm_num)
        exact h1.trans h2
      have hratio : (1 - r) / (s * (1 + s)) ≤ (4 / 3 : ℝ) * (1 - r) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sub_nonneg.mpr hr1]
      calc (cdf (gaussianReal 0 1) (x / s) : ℝ) - cdf (gaussianReal 0 1) x
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) * (x / s - x) := hm
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((1 - r) / (s * (1 + s))) *
              (x * Real.exp (-(x ^ 2 / 2))) := by rw [hsub]; ring
        _ ≤ (2 / 5 : ℝ) * ((4 / 3 : ℝ) * (1 - r)) * (2 / 3 : ℝ) := by
            have := inv_sqrt_two_pi_le_two_fifths; have : 0 ≤ 1 - r := sub_nonneg.mpr hr1
            gcongr
        _ ≤ (2 / 3 : ℝ) * (1 - r) := by nlinarith [sub_nonneg.mpr hr1]
    rw [kolmogorovSmirnovDist_le_iff]; intro x
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hvr x, sub_zero]
    change |(cdf (gaussianReal 0 1) x : ℝ) - cdf (gaussianReal 0 1) (x / s)| ≤ _
    rcases le_total 0 x with hx | hx
    · exact h_nonneg x hx
    · rw [show |(cdf (gaussianReal 0 1) x : ℝ) - cdf (gaussianReal 0 1) (x / s)| =
          |(cdf (gaussianReal 0 1) (-x) : ℝ) - cdf (gaussianReal 0 1) ((-x) / s)| by
        rw [neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg x,
          TauCeti.Probability.cdf_gaussianReal_zero_one_neg (x / s),
          show (1 - (cdf (gaussianReal 0 1) x : ℝ)) - (1 - cdf (gaussianReal 0 1) (x / s)) =
            -((cdf (gaussianReal 0 1) x : ℝ) - cdf (gaussianReal 0 1) (x / s)) by ring, abs_neg]]
      exact h_nonneg (-x) (neg_nonneg.mpr hx)

private lemma kolmogorovSmirnovDist_gaussianReal_zero_le_two_thirds_variance_diff
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hmax : 0 < max v₁ v₂) :
    kolmogorovSmirnovDist (gaussianReal 0 ⟨v₁, hv₁⟩) (gaussianReal 0 ⟨v₂, hv₂⟩) ≤
      (2 / 3 : ℝ) * |v₁ - v₂| / max v₁ v₂ := by
  have hordered : ∀ a b : ℝ, (ha : 0 ≤ a) → (hb : 0 ≤ b) → 0 < a → b ≤ a →
      kolmogorovSmirnovDist (gaussianReal 0 ⟨a, ha⟩) (gaussianReal 0 ⟨b, hb⟩) ≤
        (2 / 3 : ℝ) * |a - b| / a := fun a b ha hb ha_pos hba ↦ by
    let va : ℝ≥0 := ⟨a, ha⟩
    let vb : ℝ≥0 := ⟨b, hb⟩
    set s : ℝ := Real.sqrt a
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ha_pos
    set r : ℝ := b / a
    have hr0 : 0 ≤ r := div_nonneg hb ha_pos.le
    have hr1 : r ≤ 1 := (div_le_one ha_pos).mpr hba
    let vr : ℝ≥0 := ⟨r, hr0⟩
    change kolmogorovSmirnovDist (gaussianReal 0 va) (gaussianReal 0 vb) ≤ _
    have hmap1 : (gaussianReal 0 va).map (fun x : ℝ ↦ s⁻¹ * x + 0) = gaussianReal 0 1 := by
      rw [show (fun x : ℝ ↦ s⁻¹ * x + 0) = fun x : ℝ ↦ s⁻¹ * x from funext fun _ ↦ add_zero _,
        gaussianReal_map_const_mul, mul_zero]
      congr 1; apply NNReal.eq; change (s⁻¹) ^ 2 * a = 1
      rw [inv_pow, Real.sq_sqrt ha, inv_mul_cancel₀ ha_pos.ne']
    have hmap2 : (gaussianReal 0 vb).map (fun x : ℝ ↦ s⁻¹ * x + 0) = gaussianReal 0 vr := by
      rw [show (fun x : ℝ ↦ s⁻¹ * x + 0) = fun x : ℝ ↦ s⁻¹ * x from funext fun _ ↦ add_zero _,
        gaussianReal_map_const_mul, mul_zero]
      congr 1; apply NNReal.eq; change (s⁻¹) ^ 2 * b = b / a
      rw [inv_pow, Real.sq_sqrt ha, div_eq_inv_mul]
    rw [← kolmogorovSmirnovDist_map_affine (gaussianReal 0 va) (gaussianReal 0 vb)
        (inv_pos.mpr hs_pos) 0, hmap1, hmap2]
    refine (kolmogorovSmirnovDist_gaussianReal_zero_one_var_scale_le hr0 hr1).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]; dsimp only [r]; field_simp [ha_pos.ne']
  rcases le_total v₂ v₁ with hle | hle
  · rw [max_eq_left hle] at hmax ⊢; exact hordered v₁ v₂ hv₁ hv₂ hmax hle
  · rw [max_eq_right hle] at hmax ⊢
    rw [kolmogorovSmirnovDist_comm, abs_sub_comm v₁ v₂]
    exact hordered v₂ v₁ hv₂ hv₁ hmax hle

end ElementaryBounds

/-! ## Constrained Cubic Centering Inequality -/

section ConstrainedCubicCentering

private lemma abs_sub_cube_le_constrained {m : ℝ} (hm1 : 64 / 100 ≤ m) (hm2 : m ≤ 75 / 100)
    (u : ℝ) :
    |u - m| ^ 3 ≤ (13 / 10 : ℝ) * |u| ^ 3 - 7 * m ^ 2 * (u - m) + (2 / 5 : ℝ) * (u ^ 2 - 1) := by
  by_cases hum : m ≤ u
  · set t : ℝ := u - m
    have ht : 0 ≤ t := sub_nonneg.mpr hum
    rw [abs_of_nonneg ht, abs_of_pos (by linarith : 0 < u), show u = m + t by linarith]
    set A : ℝ := 39 / 10 * m + 4 / 10
    set B : ℝ := 31 / 10 * m ^ 2 - 8 / 10 * m
    set C : ℝ := 13 / 10 * m ^ 3 + 4 / 10 * m ^ 2 - 4 / 10
    have hA : 0 < A := by dsimp only [A]; linarith
    have hdisc : 0 ≤ 4 * A * C - B ^ 2 := by
      have hid : 4 * A * C - B ^ 2 = (1067 / 100 : ℝ) * m ^ 4 + (1328 / 100 : ℝ) * m ^ 3 -
          (624 / 100 : ℝ) * m - 64 / 100 := by dsimp only [A, B, C]; ring
      rw [hid]; have : (4096 / 10000 : ℝ) ≤ m ^ 2 := by nlinarith
      have : (262144 / 1000000 : ℝ) ≤ m ^ 3 := by nlinarith
      nlinarith
    have hquad : 0 ≤ A * t ^ 2 - B * t + C := by nlinarith [sq_nonneg (2 * A * t - B)]
    have hdiff : (13 / 10 : ℝ) * (m + t) ^ 3 - 7 * m ^ 2 * t +
        (2 / 5 : ℝ) * ((m + t) ^ 2 - 1) - t ^ 3 =
        (3 / 10 : ℝ) * t ^ 3 + (A * t ^ 2 - B * t + C) := by dsimp only [A, B, C]; ring
    linarith [show 0 ≤ (3 / 10 : ℝ) * t ^ 3 by positivity]
  · push Not at hum
    by_cases hu0 : 0 ≤ u
    · set s : ℝ := m - u
      have hs0 : 0 ≤ s := by linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hum.le), abs_of_nonneg hu0,
        show -(u - m) = s by linarith, show u - m = -s by linarith, show u = m - s by linarith]
      have h1 : 0 ≤ (39 / 10 : ℝ) * m + 4 / 10 - (23 / 10 : ℝ) * s := by linarith
      have h2 : 0 ≤ (31 / 10 : ℝ) * m ^ 2 - (8 / 10 : ℝ) * m := by nlinarith
      have h3 : 0 ≤ (13 / 10 : ℝ) * m ^ 3 + (4 / 10 : ℝ) * m ^ 2 - 4 / 10 := by
        have : (4096 / 10000 : ℝ) ≤ m ^ 2 := by nlinarith
        nlinarith
      have hdiff : (13 / 10 : ℝ) * (m - s) ^ 3 - 7 * m ^ 2 * -s +
          (2 / 5 : ℝ) * ((m - s) ^ 2 - 1) - s ^ 3 =
          s ^ 2 * ((39 / 10 : ℝ) * m + 4 / 10 - (23 / 10 : ℝ) * s) +
            s * ((31 / 10 : ℝ) * m ^ 2 - (8 / 10 : ℝ) * m) +
            ((13 / 10 : ℝ) * m ^ 3 + (4 / 10 : ℝ) * m ^ 2 - 4 / 10) := by ring
      nlinarith [sq_nonneg s]
    · push Not at hu0
      set t : ℝ := -u
      have ht : 0 ≤ t := by linarith
      rw [abs_of_nonpos (by linarith : u - m ≤ 0), abs_of_neg hu0,
        show -(u - m) = t + m by linarith, show u - m = -(t + m) by linarith,
        show u = -t by linarith, neg_sq]
      set A : ℝ := 4 / 10 - (36 / 100 : ℝ) * m
      set B : ℝ := (1808 / 1000 : ℝ) * m ^ 2
      set C : ℝ := 6 * m ^ 3 - 4 / 10
      have hA : 0 < A := by dsimp only [A]; linarith
      have hdisc : 0 ≤ 4 * A * C - B ^ 2 := by
        have hid : 4 * A * C - B ^ 2 =
            m ^ 3 * ((96 / 10 : ℝ) - (11908864 / 1000000 : ℝ) * m) +
              (576 / 1000 : ℝ) * m - 64 / 100 := by dsimp only [A, B, C]; ring
        rw [hid]
        by_cases hm70 : m ≤ 70 / 100
        · have : (64 / 100 : ℝ) ^ 2 ≤ m ^ 2 := by nlinarith
          have : (64 / 100 : ℝ) ^ 3 ≤ m ^ 3 := by nlinarith
          have : (126 / 100 : ℝ) ≤ (96 / 10 : ℝ) - (11908864 / 1000000 : ℝ) * m := by linarith
          nlinarith
        · push Not at hm70
          by_cases hm73 : m ≤ 73 / 100
          · have : (70 / 100 : ℝ) ^ 2 ≤ m ^ 2 := by nlinarith
            have : (70 / 100 : ℝ) ^ 3 ≤ m ^ 3 := by nlinarith
            have : (90 / 100 : ℝ) ≤ (96 / 10 : ℝ) - (11908864 / 1000000 : ℝ) * m := by linarith
            nlinarith
          · push Not at hm73
            have : (73 / 100 : ℝ) ^ 2 ≤ m ^ 2 := by nlinarith
            have : (73 / 100 : ℝ) ^ 3 ≤ m ^ 3 := by nlinarith
            have : (66 / 100 : ℝ) ≤ (96 / 10 : ℝ) - (11908864 / 1000000 : ℝ) * m := by linarith
            nlinarith
      have hquad : 0 ≤ A * t ^ 2 - B * t + C := by nlinarith [sq_nonneg (2 * A * t - B)]
      have hdiff : (13 / 10 : ℝ) * t ^ 3 - 7 * m ^ 2 * -(t + m) +
          (2 / 5 : ℝ) * (t ^ 2 - 1) - (t + m) ^ 3 =
          (3 / 10 : ℝ) * t * (t - (22 / 5 : ℝ) * m) ^ 2 + (A * t ^ 2 - B * t + C) := by
        dsimp only [A, B, C]; ring
      linarith [show 0 ≤ (3 / 10 : ℝ) * t * (t - (22 / 5 : ℝ) * m) ^ 2 by positivity]

private lemma sum_abs_sub_avg_cube_le_thirteen_tenths {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ)
    (hsq : (1 / (n : ℝ)) * ∑ i : Fin n, z i ^ 2 = 1)
    (hm1 : (64 / 100 : ℝ) ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, z i|)
    (hm2 : |(1 / (n : ℝ)) * ∑ i : Fin n, z i| ≤ 75 / 100) :
    ∑ i : Fin n, |z i - (1 / (n : ℝ)) * ∑ j : Fin n, z j| ^ 3 ≤
      (13 / 10 : ℝ) * ∑ i : Fin n, |z i| ^ 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m : ℝ := (1 / (n : ℝ)) * ∑ j : Fin n, z j
  have hsum_z : ∑ i : Fin n, (z i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [m]; field_simp [hn_pos.ne']; ring
  have hsum_sq : ∑ i : Fin n, (z i ^ 2 - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have h1 := congrArg ((n : ℝ) * ·) hsq; field_simp [hn_pos.ne'] at h1; linarith
  rcases le_total 0 m with hm_nn | hm_np
  · rw [abs_of_nonneg hm_nn] at hm1 hm2
    calc ∑ i : Fin n, |z i - m| ^ 3
        ≤ ∑ i : Fin n, ((13 / 10 : ℝ) * |z i| ^ 3 - 7 * m ^ 2 * (z i - m) +
            (2 / 5 : ℝ) * (z i ^ 2 - 1)) :=
          Finset.sum_le_sum fun i _ ↦ abs_sub_cube_le_constrained hm1 hm2 (z i)
      _ = (13 / 10 : ℝ) * (∑ i : Fin n, |z i| ^ 3) - 7 * m ^ 2 * (∑ i : Fin n, (z i - m)) +
            (2 / 5 : ℝ) * (∑ i : Fin n, (z i ^ 2 - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ = (13 / 10 : ℝ) * ∑ i : Fin n, |z i| ^ 3 := by
          rw [hsum_z, hsum_sq, mul_zero, mul_zero, sub_zero, add_zero]
  · rw [abs_of_nonpos hm_np] at hm1 hm2
    calc ∑ i : Fin n, |z i - m| ^ 3
        = ∑ i : Fin n, |(-z i) - (-m)| ^ 3 := Finset.sum_congr rfl fun i _ ↦ by
            rw [show (-z i) - (-m) = -(z i - m) by ring, abs_neg]
      _ ≤ ∑ i : Fin n, ((13 / 10 : ℝ) * |-z i| ^ 3 - 7 * (-m) ^ 2 * ((-z i) - (-m)) +
            (2 / 5 : ℝ) * ((-z i) ^ 2 - 1)) :=
          Finset.sum_le_sum fun i _ ↦ abs_sub_cube_le_constrained hm1 hm2 (-z i)
      _ = (13 / 10 : ℝ) * (∑ i : Fin n, |z i| ^ 3) + 7 * m ^ 2 * (∑ i : Fin n, (z i - m)) +
            (2 / 5 : ℝ) * (∑ i : Fin n, (z i ^ 2 - 1)) := by
          simp_rw [abs_neg, neg_sq, show ∀ i, (-z i) - (-m) = -(z i - m) by intro i; ring,
            mul_neg, sub_neg_eq_add]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ = (13 / 10 : ℝ) * ∑ i : Fin n, |z i| ^ 3 := by
          rw [hsum_z, hsum_sq, mul_zero, mul_zero, add_zero, add_zero]

private lemma sum_centered_cube_div_sigma_le {n : ℕ} (hn : 0 < n) {θ : Fin n → ℝ}
    (hθ : ∑ i : Fin n, θ i ^ 2 = 1)
    (hc : (∑ i : Fin n, θ i) ^ 2 / (n : ℝ) ≤ 545 / 1000) :
    let σ₁ : ℝ := Real.sqrt (1 - (∑ i : Fin n, θ i) ^ 2 / (n : ℝ))
    (∑ i : Fin n, |θ i - (∑ j : Fin n, θ j) / (n : ℝ)| ^ 3) / σ₁ ^ 3 ≤
      (17 / 4 : ℝ) * ∑ i : Fin n, |θ i| ^ 3 := by
  intro σ₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ₁Sq_pos : 0 < 1 - (∑ i : Fin n, θ i) ^ 2 / (n : ℝ) := by linarith
  have hσ₁_pos : 0 < σ₁ := Real.sqrt_pos.mpr hσ₁Sq_pos
  have hσ₁_sq : σ₁ ^ 2 = 1 - (∑ i : Fin n, θ i) ^ 2 / (n : ℝ) := Real.sq_sqrt hσ₁Sq_pos.le
  have hsum_nn : 0 ≤ ∑ i : Fin n, |θ i| ^ 3 := Finset.sum_nonneg fun _ _ ↦ by positivity
  by_cases hc42 : (∑ i : Fin n, θ i) ^ 2 / (n : ℝ) ≤ 42 / 100
  · have hcoeff : (3 / 2 : ℝ) / σ₁ ^ 3 ≤ 17 / 4 := by
      rw [div_le_iff₀ (pow_pos hσ₁_pos 3)]
      have hsq : ((3 / 2 : ℝ)) ^ 2 ≤ ((17 / 4 : ℝ) * σ₁ ^ 3) ^ 2 := by
        rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, hσ₁_sq]
        have hlo3 : (58 / 100 : ℝ) ^ 3 ≤ (1 - (∑ i : Fin n, θ i) ^ 2 / (n : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 3
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    calc (∑ i : Fin n, |θ i - (∑ j : Fin n, θ j) / (n : ℝ)| ^ 3) / σ₁ ^ 3
        ≤ ((3 / 2 : ℝ) * ∑ i : Fin n, |θ i| ^ 3) / σ₁ ^ 3 :=
          div_le_div_of_nonneg_right (sum_abs_sub_avg_cube_le hn θ) (pow_nonneg hσ₁_pos.le 3)
      _ = ((3 / 2 : ℝ) / σ₁ ^ 3) * ∑ i : Fin n, |θ i| ^ 3 := by ring
      _ ≤ (17 / 4 : ℝ) * ∑ i : Fin n, |θ i| ^ 3 := mul_le_mul_of_nonneg_right hcoeff hsum_nn
  · push Not at hc42
    set sn : ℝ := Real.sqrt (n : ℝ)
    have hsn_pos : 0 < sn := Real.sqrt_pos.mpr hn_pos
    have hsn_sq : sn ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    let z : Fin n → ℝ := fun i ↦ sn * θ i
    have hz_sq : (1 / (n : ℝ)) * ∑ i : Fin n, z i ^ 2 = 1 := by
      simp_rw [z, mul_pow, ← Finset.mul_sum, hθ, mul_one, hsn_sq]; field_simp [hn_pos.ne']
    have hz_avg_sq : ((1 / (n : ℝ)) * ∑ i : Fin n, z i) ^ 2 =
        (∑ i : Fin n, θ i) ^ 2 / (n : ℝ) := by
      simp_rw [z, ← Finset.mul_sum, mul_pow, one_div_pow, hsn_sq]; field_simp [hn_pos.ne']
    have hm1 : (64 / 100 : ℝ) ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, z i| :=
      le_of_sq_le_sq (by rw [sq_abs, hz_avg_sq]; linarith) (abs_nonneg _)
    have hm2 : |(1 / (n : ℝ)) * ∑ i : Fin n, z i| ≤ 75 / 100 :=
      le_of_sq_le_sq (by rw [sq_abs, hz_avg_sq]; linarith) (by norm_num)
    have hcube_z := sum_abs_sub_avg_cube_le_thirteen_tenths hn z hz_sq hm1 hm2
    have hcube_θ : ∑ i : Fin n, |θ i - (∑ j : Fin n, θ j) / (n : ℝ)| ^ 3 ≤
        (13 / 10 : ℝ) * ∑ i : Fin n, |θ i| ^ 3 := by
      have hscale_lhs : ∑ i : Fin n, |z i - (1 / (n : ℝ)) * ∑ j : Fin n, z j| ^ 3 =
          sn ^ 3 * ∑ i : Fin n, |θ i - (∑ j : Fin n, θ j) / (n : ℝ)| ^ 3 := by
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfac : z i - (1 / (n : ℝ)) * ∑ j : Fin n, z j =
            sn * (θ i - (∑ j : Fin n, θ j) / (n : ℝ)) := by
          dsimp only [z]; rw [← Finset.mul_sum]; ring
        rw [hfac, abs_mul, abs_of_pos hsn_pos, mul_pow]
      have hscale_rhs : ∑ i : Fin n, |z i| ^ 3 = sn ^ 3 * ∑ i : Fin n, |θ i| ^ 3 := by
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [z]; rw [abs_mul, abs_of_pos hsn_pos, mul_pow]
      rw [hscale_lhs, hscale_rhs] at hcube_z
      exact le_of_mul_le_mul_left (by linarith) (pow_pos hsn_pos 3)
    have hcoeff : (13 / 10 : ℝ) / σ₁ ^ 3 ≤ 17 / 4 := by
      rw [div_le_iff₀ (pow_pos hσ₁_pos 3)]
      have hsq : ((13 / 10 : ℝ)) ^ 2 ≤ ((17 / 4 : ℝ) * σ₁ ^ 3) ^ 2 := by
        rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, hσ₁_sq]
        have hlo3 : (455 / 1000 : ℝ) ^ 3 ≤ (1 - (∑ i : Fin n, θ i) ^ 2 / (n : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 3
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    calc (∑ i : Fin n, |θ i - (∑ j : Fin n, θ j) / (n : ℝ)| ^ 3) / σ₁ ^ 3
        ≤ ((13 / 10 : ℝ) * ∑ i : Fin n, |θ i| ^ 3) / σ₁ ^ 3 :=
          div_le_div_of_nonneg_right hcube_θ (pow_nonneg hσ₁_pos.le 3)
      _ = ((13 / 10 : ℝ) / σ₁ ^ 3) * ∑ i : Fin n, |θ i| ^ 3 := by ring
      _ ≤ (17 / 4 : ℝ) * ∑ i : Fin n, |θ i| ^ 3 := mul_le_mul_of_nonneg_right hcoeff hsum_nn

end ConstrainedCubicCentering

/-! ## Exchangeable Vector Moments and Permutation Disintegration -/

section ExchangeableVectorHelpers

private lemma integrable_abs_cube_of_memLp_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 3 P) : Integrable (fun ω ↦ |f ω| ^ 3) P := by
  simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
    hf.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma exchangeable_vec_variance_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hn : 2 ≤ n) {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hmeas : ∀ i : Fin n, AEMeasurable (X i) P) (hExch : IsExchangeableVec P X)
    (hmean : ∫ ω, X ⟨0, by omega⟩ ω ∂P = 0) (hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1)
    (h2 : MemLp (X ⟨0, by omega⟩) 2 P) (θ : Fin n → ℝ) :
    variance (fun ω ↦ ∑ i : Fin n, θ i * X i ω) P =
      (1 - ∫ ω, X ⟨0, by omega⟩ ω * X ⟨1, by omega⟩ ω ∂P) * (∑ i : Fin n, θ i ^ 2) +
        (∫ ω, X ⟨0, by omega⟩ ω * X ⟨1, by omega⟩ ω ∂P) * (∑ i : Fin n, θ i) ^ 2 := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let δ₀ : ℝ := ∫ ω, X i0 ω * X ⟨1, by omega⟩ ω ∂P
  have hX2 : ∀ i : Fin n, MemLp (X i) 2 P := fun i ↦
    (hExch.identDistrib hmeas i i0).memLp_iff.mpr h2
  have hXi_mean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0 := fun i ↦
    ((hExch.identDistrib hmeas i i0).integral_eq).trans hmean
  have hXi_sq : ∀ i : Fin n, ∫ ω, X i ω ^ 2 ∂P = 1 := fun i ↦
    (((hExch.identDistrib hmeas i i0).comp (measurable_id.pow_const 2)).integral_eq).trans hsq
  have hX_off : ∀ i j : Fin n, i ≠ j → ∫ ω, X i ω * X j ω ∂P = δ₀ := fun i j hij ↦
    ((hExch.identDistrib_pair hn hmeas hij).comp (measurable_fst.mul measurable_snd)).integral_eq
  let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin n, θ i * X i ω
  have hZ2 : MemLp Z 2 P := memLp_finsetSum Finset.univ fun i _ ↦ (hX2 i).const_mul (θ i)
  have hZmean : ∫ ω, Z ω ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ ((hX2 i).integrable one_le_two).const_mul (θ i)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hXi_mean i, mul_zero]
  have hmul_int : ∀ i j : Fin n, Integrable (fun ω ↦ θ i * θ j * (X i ω * X j ω)) P :=
    fun i j ↦ ((hX2 i).integrable_mul (hX2 j)).const_mul _
  rw [variance_eq_integral hZ2.aestronglyMeasurable.aemeasurable, hZmean]; simp only [sub_zero]
  have hZsq : ∀ ω, Z ω ^ 2 = ∑ i : Fin n, ∑ j : Fin n, θ i * θ j * (X i ω * X j ω) := fun ω ↦ by
    dsimp only [Z]; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hZsq),
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hmul_int i j]
  have hrow : ∀ i : Fin n,
      (∫ ω, ∑ j : Fin n, θ i * θ j * (X i ω * X j ω) ∂P) =
        (1 - δ₀) * θ i ^ 2 + δ₀ * (θ i * ∑ j : Fin n, θ j) := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hmul_int i j,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∫ ω, θ i * θ i * (X i ω * X i ω) ∂P = θ i ^ 2 := by
      rw [integral_const_mul, show ∫ ω, X i ω * X i ω ∂P = 1 by simpa [sq] using hXi_sq i]; ring
    have hoff : ∑ j ∈ Finset.univ.erase i, ∫ ω, θ i * θ j * (X i ω * X j ω) ∂P =
        δ₀ * θ i * ((∑ j : Fin n, θ j) - θ i) := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          ∫ ω, θ i * θ j * (X i ω * X j ω) ∂P = δ₀ * θ i * θ j := fun j hj ↦ by
        rw [integral_const_mul, hX_off i j (Finset.ne_of_mem_erase hj).symm]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        ← Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i)]; ring
    rw [hdiag, hoff]; ring
  calc ∑ i : Fin n, ∫ ω, ∑ j : Fin n, θ i * θ j * (X i ω * X j ω) ∂P
      = ∑ i : Fin n, ((1 - δ₀) * θ i ^ 2 + δ₀ * (θ i * ∑ j : Fin n, θ j)) :=
        Finset.sum_congr rfl fun i _ ↦ hrow i
    _ = (1 - δ₀) * (∑ i : Fin n, θ i ^ 2) + δ₀ * (∑ i : Fin n, θ i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sq]

private lemma aemeasurable_kolmogorovSmirnovDist_of_rat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {κ₁ κ₂ : Ω → Measure ℝ}
    (h1 : ∀ q : ℚ, AEMeasurable (fun ω ↦ (cdf (κ₁ ω) q : ℝ)) P)
    (h2 : ∀ q : ℚ, AEMeasurable (fun ω ↦ (cdf (κ₂ ω) q : ℝ)) P) :
    AEMeasurable (fun ω ↦ kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω)) P := by
  have hrat : (fun ω ↦ kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω)) =
      fun ω ↦ (⨆ q : ℚ, ENNReal.ofReal |(cdf (κ₁ ω) q : ℝ) - cdf (κ₂ ω) q|).toReal := by
    ext ω; rw [kolmogorovSmirnovDist_eq_sSup_rat]
    have hle1 : ∀ q : ℚ, |(cdf (κ₁ ω) q : ℝ) - cdf (κ₂ ω) q| ≤ 1 := fun q ↦
      (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ q).trans (kolmogorovSmirnovDist_le_one _ _)
    have hne_top : (⨆ q : ℚ, ENNReal.ofReal |(cdf (κ₁ ω) q : ℝ) - cdf (κ₂ ω) q|) ≠ ⊤ :=
      ne_of_lt ((iSup_le fun q ↦ by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hle1 q)).trans_lt
        ENNReal.one_lt_top)
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨q, rfl⟩
      exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm.le.trans
        (ENNReal.toReal_mono hne_top (le_iSup (fun q' : ℚ ↦
          ENNReal.ofReal |(cdf (κ₁ ω) q' : ℝ) - cdf (κ₂ ω) q'|) q))
    · have hs_nn : 0 ≤ sSup (Set.range fun q : ℚ ↦ |(cdf (κ₁ ω) q : ℝ) - cdf (κ₂ ω) q|) :=
        Real.sSup_nonneg fun y hy ↦ by rcases hy with ⟨q, rfl⟩; exact abs_nonneg _
      rw [← ENNReal.ofReal_le_ofReal_iff hs_nn, ENNReal.ofReal_toReal hne_top]
      exact iSup_le fun q ↦ ENNReal.ofReal_le_ofReal
        (le_csSup ⟨1, fun y hy ↦ by rcases hy with ⟨q', rfl⟩; exact hle1 q'⟩ ⟨q, rfl⟩)
  rw [hrat]
  exact (AEMeasurable.iSup fun q ↦ ((h1 q).sub (h2 q)).norm.ennreal_ofReal).ennreal_toReal

private lemma aemeasurable_cdf_gaussianReal_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (v : ℝ≥0) (x : ℝ) :
    AEMeasurable (fun ω ↦ (cdf (gaussianReal (Y ω) v) x : ℝ)) P := by
  have hshift : (fun ω ↦ (cdf (gaussianReal (Y ω) v) x : ℝ)) =
      (fun t : ℝ ↦ (cdf (gaussianReal 0 v) t : ℝ)) ∘ (fun ω ↦ x - Y ω) := by
    ext ω; dsimp only [Function.comp_apply]
    rw [show gaussianReal (Y ω) v = (gaussianReal 0 v).map (fun z : ℝ ↦ z + Y ω) by
        rw [gaussianReal_map_add_const, zero_add],
      Measure.cdf_map _ _ (by fun_prop), cdf_eq_real]
    congr 1; ext z; simp [le_sub_iff_add_le]
  rw [hshift]
  exact (monotone_cdf (gaussianReal 0 v)).measurable.comp_aemeasurable (aemeasurable_const.sub hY)

private lemma cdf_perm_map_eq_avg {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (f : Equiv.Perm (Fin n) → ℝ) (x : ℝ) :
    (cdf ((Equiv.Perm.uniformMeasure (Fin n)).map f) x : ℝ) =
      ((n.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin n),
        Set.indicator {π' : Equiv.Perm (Fin n) | f π' ≤ x} (fun _ ↦ (1 : ℝ)) π := by
  classical
  rw [Measure.cdf_map _ _ (measurable_of_countable f).aemeasurable x,
    show f ⁻¹' Set.Iic x = {π : Equiv.Perm (Fin n) | f π ≤ x} from rfl,
    Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin, div_eq_inv_mul]
  congr 1
  rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg (fun S : Finset _ ↦ (S.card : ℝ)) (by ext π; simp)

private lemma cdf_vecLinear_eq_integral_perm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hExch : IsExchangeableVec P X) (θ : Fin n → ℝ) (x : ℝ) :
    (cdf (P.map fun ω ↦ ∑ i : Fin n, θ i * X i ω) x : ℝ) =
      ∫ ω, cdf ((Equiv.Perm.uniformMeasure (Fin n)).map
        fun π : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, θ i * X (π i) ω) x ∂P := by
  have hae_perm : ∀ π : Equiv.Perm (Fin n),
      AEMeasurable (fun ω ↦ ∑ i : Fin n, θ i * X (π i) ω) P := fun π ↦
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hmeas (π i)).const_mul (θ i)
  have hmap_perm : ∀ π : Equiv.Perm (Fin n),
      P.map (fun ω ↦ ∑ i : Fin n, θ i * X (π i) ω) =
        P.map (fun ω ↦ ∑ i : Fin n, θ i * X i ω) := fun π ↦ by
    have hdot : Measurable (fun v : Fin n → ℝ ↦ ∑ i : Fin n, θ i * v i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
    rw [show (fun ω ↦ ∑ i : Fin n, θ i * X (π i) ω) =
          (fun v : Fin n → ℝ ↦ ∑ i : Fin n, θ i * v i) ∘ (fun ω i ↦ X (π i) ω) from rfl,
      show (fun ω ↦ ∑ i : Fin n, θ i * X i ω) =
          (fun v : Fin n → ℝ ↦ ∑ i : Fin n, θ i * v i) ∘ (fun ω i ↦ X i ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hdot.aemeasurable
        (AEMeasurable.of_eval fun i ↦ hmeas (π i)),
      ← AEMeasurable.map_map_of_aemeasurable hdot.aemeasurable
        (AEMeasurable.of_eval hmeas), (isExchangeableVec_iff.mp hExch) π]
  have hpw : ∀ ω, (cdf ((Equiv.Perm.uniformMeasure (Fin n)).map
      fun π : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, θ i * X (π i) ω) x : ℝ) =
      ((n.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin n),
        Set.indicator {ω' | ∑ i : Fin n, θ i * X (π i) ω' ≤ x} (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    rw [cdf_perm_map_eq_avg]; rfl
  simp_rw [hpw]
  have hint : ∀ π : Equiv.Perm (Fin n),
      Integrable (fun ω ↦ Set.indicator {ω' | ∑ i : Fin n, θ i * X (π i) ω' ≤ x}
        (fun _ ↦ (1 : ℝ)) ω) P := fun π ↦
    (integrable_const (1 : ℝ)).indicator₀ ((hae_perm π).nullMeasurable measurableSet_Iic)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun π _ ↦ hint π]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      ∫ ω, Set.indicator {ω' | ∑ i : Fin n, θ i * X (π i) ω' ≤ x} (fun _ ↦ (1 : ℝ)) ω ∂P =
        cdf (P.map fun ω ↦ ∑ i : Fin n, θ i * X i ω) x := fun π ↦ by
    change ∫ ω, ((fun ω' ↦ ∑ i : Fin n, θ i * X (π i) ω') ⁻¹' Set.Iic x).indicator
      (fun _ ↦ (1 : ℝ)) ω ∂P = _
    rw [integral_indicator₀ ((hae_perm π).nullMeasurable measurableSet_Iic),
      setIntegral_const, smul_eq_mul, mul_one, ← hmap_perm π,
      Measure.cdf_map P _ (hae_perm π) x]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [show (n.factorial : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private lemma integrable_cdf_vecPerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (θ : Fin n → ℝ) (x : ℝ) :
    Integrable (fun ω ↦ (cdf ((Equiv.Perm.uniformMeasure (Fin n)).map
      fun π : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, θ i * X (π i) ω) x : ℝ)) P := by
  have hae_perm : ∀ π : Equiv.Perm (Fin n),
      AEMeasurable (fun ω ↦ ∑ i : Fin n, θ i * X (π i) ω) P := fun π ↦
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hmeas (π i)).const_mul (θ i)
  have hpw : (fun ω ↦ (cdf ((Equiv.Perm.uniformMeasure (Fin n)).map
      fun π : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, θ i * X (π i) ω) x : ℝ)) =
      fun ω ↦ ((n.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin n),
        Set.indicator {ω' | ∑ i : Fin n, θ i * X (π i) ω' ≤ x} (fun _ ↦ (1 : ℝ)) ω :=
    funext fun ω ↦ by rw [cdf_perm_map_eq_avg]; rfl
  rw [hpw]
  exact (integrable_finsetSum Finset.univ fun π _ ↦ (integrable_const (1 : ℝ)).indicator₀
    ((hae_perm π).nullMeasurable measurableSet_Iic)).const_mul _

private lemma perm_ks_pointwise_le {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {θ x : Fin n → ℝ} (hθ : ∑ i : Fin n, θ i ^ 2 = 1)
    {σ₁Sq : ℝ} (hσ₁Sq_eq : σ₁Sq = 1 - (∑ i : Fin n, θ i) ^ 2 / (n : ℝ))
    (hσ₁Sq_pos : 0 < σ₁Sq) :
    let θSum : ℝ := ∑ i : Fin n, θ i
    let θc : Fin n → ℝ := fun i ↦ θ i - θSum / (n : ℝ)
    let xbar : ℝ := (1 / (n : ℝ)) * ∑ j : Fin n, x j
    let sLo : ℝ := Real.sqrt (79 / 100 : ℝ) * Real.sqrt σ₁Sq
    kolmogorovSmirnovDist
        ((Equiv.Perm.uniformMeasure (Fin n)).map fun π ↦ ∑ i : Fin n, θ i * x (π i))
        (gaussianReal (θSum * xbar) ⟨σ₁Sq, hσ₁Sq_pos.le⟩) ≤
      (100 / 21 : ℝ) * (((n : ℝ) / ((n : ℝ) - 1)) * |(1 / (n : ℝ)) * (∑ j : Fin n, x j ^ 2) - 1| +
        ((n : ℝ) / ((n : ℝ) - 1)) * xbar ^ 2 + 1 / ((n : ℝ) - 1)) +
      (451 / ((n : ℝ) * sLo ^ 3)) * (∑ i : Fin n, |θc i| ^ 3) *
        ((3 / 2 : ℝ) * ∑ j : Fin n, |x j| ^ 3) := by
  intro θSum θc xbar sLo
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hθc_sum : ∑ i : Fin n, θc i = 0 := by
    simp only [θc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  have hθc_sq : ∑ i : Fin n, θc i ^ 2 = σ₁Sq := by
    simp_rw [θc, show ∀ i : Fin n, (θ i - θSum / (n : ℝ)) ^ 2 =
      θ i ^ 2 - (2 * θSum / (n : ℝ)) * θ i + (θSum / (n : ℝ)) ^ 2 from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hθ]
    change 1 - (2 * θSum / (n : ℝ)) * θSum + (n : ℝ) * (θSum / (n : ℝ)) ^ 2 = σ₁Sq
    rw [hσ₁Sq_eq]; field_simp [hn_pos.ne']; ring
  let a : Fin n → Fin n → ℝ := fun i j ↦ θc i * (x j - xbar)
  let v₁ : ℝ≥0 := ⟨σ₁Sq, hσ₁Sq_pos.le⟩
  have ha_dc : IsDoublyCenteredMatrix a := by
    rw [isDoublyCenteredMatrix_iff]; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp_rw [a, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [xbar]; field_simp [hn_pos.ne']; ring
    · simp_rw [a, ← Finset.sum_mul, hθc_sum, zero_mul]
  have hperm_eq : (fun π : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, θ i * x (π i)) =
      (fun z : ℝ ↦ z + θSum * xbar) ∘ permLinearStat a := funext fun π ↦ by
    dsimp only [Function.comp_apply]; rw [permLinearStat_apply]
    have h1 : ∑ i : Fin n, a i (π i) =
        (∑ i : Fin n, θc i * x (π i)) - (∑ i : Fin n, θc i) * xbar := by
      simp_rw [a, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h2 : ∑ i : Fin n, θc i * x (π i) =
        (∑ i : Fin n, θ i * x (π i)) - (θSum / (n : ℝ)) * ∑ i : Fin n, x (π i) := by
      simp_rw [θc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, hθc_sum, zero_mul, sub_zero, h2, Equiv.sum_comp π x]; dsimp only [xbar]; ring
  set σωSq : ℝ := (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2
  have hσωSq_eq : σωSq = ((n : ℝ) / ((n : ℝ) - 1)) * σ₁Sq *
      ((1 / (n : ℝ)) * (∑ j : Fin n, x j ^ 2) - xbar ^ 2) := by
    have hx_sq : ∑ j : Fin n, (x j - xbar) ^ 2 = (∑ j : Fin n, x j ^ 2) - (n : ℝ) * xbar ^ 2 := by
      simp_rw [show ∀ j : Fin n, (x j - xbar) ^ 2 =
        x j ^ 2 - (2 * xbar) * x j + xbar ^ 2 from fun _ ↦ by ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show ∑ j : Fin n, x j = (n : ℝ) * xbar by dsimp only [xbar]; field_simp [hn_pos.ne']]; ring
    dsimp only [σωSq]; simp_rw [a, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hθc_sq, hx_sq]
    field_simp [hn_pos.ne', hn1_pos.ne']
  set errTerm : ℝ := ((n : ℝ) / ((n : ℝ) - 1)) * |(1 / (n : ℝ)) * (∑ j : Fin n, x j ^ 2) - 1| +
    ((n : ℝ) / ((n : ℝ) - 1)) * xbar ^ 2 + 1 / ((n : ℝ) - 1)
  have herr_bd : |σωSq - σ₁Sq| / σ₁Sq ≤ errTerm := by
    have hdiff : (σωSq - σ₁Sq) / σ₁Sq =
        ((n : ℝ) / ((n : ℝ) - 1)) * ((1 / (n : ℝ)) * (∑ j : Fin n, x j ^ 2) - 1) -
          ((n : ℝ) / ((n : ℝ) - 1)) * xbar ^ 2 + 1 / ((n : ℝ) - 1) := by
      rw [hσωSq_eq]; field_simp [hσ₁Sq_pos.ne', hn1_pos.ne']; ring
    rw [show |σωSq - σ₁Sq| / σ₁Sq = |(σωSq - σ₁Sq) / σ₁Sq| by
      rw [abs_div, abs_of_pos hσ₁Sq_pos], hdiff]
    have h1 := abs_add_le
      (((n : ℝ) / ((n : ℝ) - 1)) * ((1 / (n : ℝ)) * (∑ j : Fin n, x j ^ 2) - 1) -
        ((n : ℝ) / ((n : ℝ) - 1)) * xbar ^ 2) (1 / ((n : ℝ) - 1))
    have h2 := abs_sub
      (((n : ℝ) / ((n : ℝ) - 1)) * ((1 / (n : ℝ)) * (∑ j : Fin n, x j ^ 2) - 1))
      (((n : ℝ) / ((n : ℝ) - 1)) * xbar ^ 2)
    rw [abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) - 1))] at h1
    rw [abs_mul, abs_of_pos (div_pos hn_pos hn1_pos), abs_of_nonneg (by positivity :
      0 ≤ ((n : ℝ) / ((n : ℝ) - 1)) * xbar ^ 2)] at h2
    linarith
  have hsLo_pos : 0 < sLo := by positivity
  have hsLo_sq : sLo ^ 2 = (79 / 100 : ℝ) * σ₁Sq := by
    dsimp only [sLo]; rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hσ₁Sq_pos.le]
  have hcub_nn : 0 ≤ (451 / ((n : ℝ) * sLo ^ 3)) * (∑ i : Fin n, |θc i| ^ 3) *
      ((3 / 2 : ℝ) * ∑ j : Fin n, |x j| ^ 3) :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity))
  by_cases hΓ : |σωSq - σ₁Sq| ≤ (21 / 100 : ℝ) * σ₁Sq
  · have hσω_ge : (79 / 100 : ℝ) * σ₁Sq ≤ σωSq := by linarith [(abs_le.mp hΓ).1]
    have hσω_pos : 0 < σωSq := by linarith
    set σω : ℝ := Real.sqrt σωSq
    have hσω_gt : 0 < σω := Real.sqrt_pos.mpr hσω_pos
    have hσω_sq : σω ^ 2 = σωSq := Real.sq_sqrt hσω_pos.le
    have hsLo_le : sLo ≤ σω := by
      rw [← Real.sqrt_sq hsLo_pos.le, hsLo_sq]; exact Real.sqrt_le_sqrt hσω_ge
    have hshift_ks : kolmogorovSmirnovDist
          ((Equiv.Perm.uniformMeasure (Fin n)).map fun π ↦ ∑ i : Fin n, θ i * x (π i))
          (gaussianReal (θSum * xbar) v₁) =
        kolmogorovSmirnovDist ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a))
          (gaussianReal 0 v₁) := by
      rw [hperm_eq, ← Measure.map_map (by fun_prop) (measurable_permLinearStat a),
        show gaussianReal (θSum * xbar) v₁ = (gaussianReal 0 v₁).map (· + θSum * xbar) by
          rw [gaussianReal_map_add_const, zero_add]]
      exact kolmogorovSmirnovDist_map_add_const _ _ (θSum * xbar)
    let vω : ℝ≥0 := ⟨σω ^ 2, sq_nonneg σω⟩
    have hvω_eq : vω = ⟨σωSq, hσω_pos.le⟩ := NNReal.eq hσω_sq
    have htri := kolmogorovSmirnovDist_triangle
      ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a)) (gaussianReal 0 vω)
      (gaussianReal 0 v₁)
    have hbolt : kolmogorovSmirnovDist
          ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a)) (gaussianReal 0 vω) ≤
        (451 / ((n : ℝ) * sLo ^ 3)) * (∑ i : Fin n, |θc i| ^ 3) *
          ((3 / 2 : ℝ) * ∑ j : Fin n, |x j| ^ 3) := by
      have hb := bolthausen_combinatorial_clt_gaussianReal hn ha_dc hσω_gt hσω_sq.symm
      have hsum_a : ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3 =
          (∑ i : Fin n, |θc i| ^ 3) * ∑ j : Fin n, |x j - xbar| ^ 3 := by
        simp_rw [a, abs_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      have hx_cub : ∑ j : Fin n, |x j - xbar| ^ 3 ≤ (3 / 2 : ℝ) * ∑ j : Fin n, |x j| ^ 3 := by
        simpa only [xbar, one_div, inv_mul_eq_div] using sum_abs_sub_avg_cube_le (by omega) x
      have hdiv_le : 451 / ((n : ℝ) * σω ^ 3) ≤ 451 / ((n : ℝ) * sLo ^ 3) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsLo_pos.le hsLo_le 3) hn_pos.le)
      calc kolmogorovSmirnovDist ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a))
              (gaussianReal 0 vω)
          ≤ (451 / ((n : ℝ) * σω ^ 3)) * ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3 := hb
        _ = (451 / ((n : ℝ) * σω ^ 3)) * (∑ i : Fin n, |θc i| ^ 3) *
              ∑ j : Fin n, |x j - xbar| ^ 3 := by rw [hsum_a]; ring
        _ ≤ (451 / ((n : ℝ) * sLo ^ 3)) * (∑ i : Fin n, |θc i| ^ 3) *
              ((3 / 2 : ℝ) * ∑ j : Fin n, |x j| ^ 3) := by gcongr
    have hvar : kolmogorovSmirnovDist (gaussianReal 0 vω) (gaussianReal 0 v₁) ≤
        (100 / 21 : ℝ) * errTerm := by
      rw [hvω_eq]
      have hvd := kolmogorovSmirnovDist_gaussianReal_zero_le_variance_diff hσω_pos.le hσ₁Sq_pos.le
        (lt_of_lt_of_le hσ₁Sq_pos (le_max_right _ _))
      calc kolmogorovSmirnovDist (gaussianReal 0 ⟨σωSq, hσω_pos.le⟩) (gaussianReal 0 v₁)
          ≤ |σωSq - σ₁Sq| / max σωSq σ₁Sq := hvd
        _ ≤ |σωSq - σ₁Sq| / σ₁Sq :=
            div_le_div_of_nonneg_left (abs_nonneg _) hσ₁Sq_pos (le_max_right _ _)
        _ ≤ (100 / 21 : ℝ) * (|σωSq - σ₁Sq| / σ₁Sq) := by
            linarith [div_nonneg (abs_nonneg (σωSq - σ₁Sq)) hσ₁Sq_pos.le]
        _ ≤ (100 / 21 : ℝ) * errTerm := mul_le_mul_of_nonneg_left herr_bd (by norm_num)
    change kolmogorovSmirnovDist
        ((Equiv.Perm.uniformMeasure (Fin n)).map fun π ↦ ∑ i : Fin n, θ i * x (π i))
        (gaussianReal (θSum * xbar) v₁) ≤ _
    rw [hshift_ks]; linarith
  · push Not at hΓ
    have h1 : (1 : ℝ) ≤ (100 / 21 : ℝ) * (|σωSq - σ₁Sq| / σ₁Sq) := by
      have hlt : (21 / 100 : ℝ) < |σωSq - σ₁Sq| / σ₁Sq := (lt_div_iff₀ hσ₁Sq_pos).mpr hΓ
      linarith
    exact (kolmogorovSmirnovDist_le_one _ _).trans (by linarith)

end ExchangeableVectorHelpers

/-! ## Main Berry–Esseen Bounds for Exchangeable and Isotropic Random Vectors -/

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exchangeable_vec_berry_esseen_main {n : ℕ} (hn4320 : 4320 ≤ n)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hmeas : ∀ i : Fin n, AEMeasurable (X i) P) (hExch : IsExchangeableVec P X)
    (hmean : ∫ ω, X ⟨0, by omega⟩ ω ∂P = 0) (hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1)
    (h3 : MemLp (X ⟨0, by omega⟩) 3 P) {θ : Fin n → ℝ} (hθ : ∑ i : Fin n, θ i ^ 2 = 1)
    (hc_big : (∑ i : Fin n, θ i) ^ 2 / (n : ℝ) < 545 / 1000) :
    let hn : 2 ≤ n := by omega
    let σSq : ℝ := variance (fun ω ↦ ∑ i : Fin n, θ i * X i ω) P
    let δ₀ : ℝ := ∫ ω, X ⟨0, by omega⟩ ω * X ⟨1, by omega⟩ ω ∂P
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ i : Fin n, θ i * X i ω))
        (gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩) ≤
      5 * vecOsc hn P X + 6 * |δ₀| + 4320 / (n : ℝ) +
        (|δ₀| + 1 / (n : ℝ)) * (∑ i : Fin n, θ i) ^ 2 +
        4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * ∑ i : Fin n, |θ i| ^ 3 := by
  intro hn σSq δ₀
  let i0 : Fin n := ⟨0, by omega⟩
  let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin n, θ i * X i ω
  let osc : ℝ := vecOsc hn P X
  let K : ℝ := ∫ ω, |X i0 ω| ^ 3 ∂P
  let θSum : ℝ := ∑ i : Fin n, θ i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge : (4320 : ℝ) ≤ n := by exact_mod_cast hn4320
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hK_nn : 0 ≤ K := integral_nonneg fun _ ↦ by positivity
  have hθ3_nn : 0 ≤ ∑ i : Fin n, |θ i| ^ 3 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hX3 : ∀ i : Fin n, MemLp (X i) 3 P := fun i ↦
    (hExch.identDistrib hmeas i i0).memLp_iff.mpr h3
  have hX2 : ∀ i : Fin n, MemLp (X i) 2 P := fun i ↦ (hX3 i).mono_exponent (by norm_num)
  have hXi_mean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0 := fun i ↦
    ((hExch.identDistrib hmeas i i0).integral_eq).trans hmean
  have hXi_cube : ∀ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂P = K := fun i ↦
    ((hExch.identDistrib hmeas i i0).comp (continuous_abs.pow 3).measurable).integral_eq
  have hσSq_eq : σSq = (1 - δ₀) + δ₀ * θSum ^ 2 := by
    have hv := exchangeable_vec_variance_eq hn hmeas hExch hmean hsq (hX2 i0) θ
    rw [hθ, mul_one] at hv; exact hv
  set σ₁Sq : ℝ := 1 - θSum ^ 2 / (n : ℝ)
  have hσ₁Sq_ge : (455 / 1000 : ℝ) < σ₁Sq := by dsimp only [σ₁Sq]; linarith
  have hσ₁Sq_pos : 0 < σ₁Sq := by linarith
  have hσ₁Sq_le1 : σ₁Sq ≤ 1 := by
    dsimp only [σ₁Sq]; linarith [div_nonneg (sq_nonneg θSum) hn_pos.le]
  set σ₁ : ℝ := Real.sqrt σ₁Sq
  have hσ₁_pos : 0 < σ₁ := Real.sqrt_pos.mpr hσ₁Sq_pos
  have hσ₁_sq : σ₁ ^ 2 = σ₁Sq := Real.sq_sqrt hσ₁Sq_pos.le
  let v₁ : ℝ≥0 := ⟨σ₁Sq, hσ₁Sq_pos.le⟩
  let v : ℝ≥0 := ⟨σSq, variance_nonneg Z P⟩
  have hv₁_eq : v₁ = ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ := NNReal.eq hσ₁_sq.symm
  let θc : Fin n → ℝ := fun i ↦ θ i - θSum / (n : ℝ)
  let Xbar : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * ∑ j : Fin n, X j ω
  let Y : Ω → ℝ := fun ω ↦ θSum * Xbar ω
  have hXbar2 : MemLp Xbar 2 P := (memLp_finsetSum Finset.univ fun j _ ↦ hX2 j).const_mul _
  have hY2 : MemLp Y 2 P := hXbar2.const_mul θSum
  have hXbar_mean : ∫ ω, Xbar ω ∂P = 0 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hX2 j).integrable one_le_two,
      Finset.sum_eq_zero fun j _ ↦ hXi_mean j, mul_zero]
  have hYmean : ∫ ω, Y ω ∂P = 0 := by rw [integral_const_mul, hXbar_mean, mul_zero]
  have hXbar_sq_le : ∫ ω, Xbar ω ^ 2 ∂P ≤ |δ₀| + 1 / (n : ℝ) := by
    have hv := exchangeable_vec_variance_eq hn hmeas hExch hmean hsq (hX2 i0)
      (fun _ : Fin n ↦ (1 / (n : ℝ)))
    have hfun : (fun ω ↦ ∑ i : Fin n, (1 / (n : ℝ)) * X i ω) = Xbar := funext fun ω ↦ by
      dsimp only [Xbar]; rw [← Finset.mul_sum]
    rw [hfun, variance_eq_integral hXbar2.aestronglyMeasurable.aemeasurable, hXbar_mean] at hv
    simp only [sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
    have hval : ∫ ω, Xbar ω ^ 2 ∂P = 1 / (n : ℝ) + (((n : ℝ) - 1) / (n : ℝ)) * δ₀ := by
      rw [hv]; field_simp [hn_pos.ne']; ring
    rw [hval]
    have hfrac : (((n : ℝ) - 1) / (n : ℝ)) * δ₀ ≤ |δ₀| :=
      (mul_le_mul_of_nonneg_left (le_abs_self δ₀) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right ((div_le_one hn_pos).mpr (by linarith))
          (abs_nonneg δ₀)).trans_eq (one_mul _))
    linarith
  have htri : kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 v) ≤
      kolmogorovSmirnovDist (P.map Z) ((P.map Y).conv (gaussianReal 0 v₁)) +
      kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 v₁)) (gaussianReal 0 v₁) +
      kolmogorovSmirnovDist (gaussianReal 0 v₁) (gaussianReal 0 1) +
      kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 v) := by
    linarith [kolmogorovSmirnovDist_triangle (P.map Z) ((P.map Y).conv (gaussianReal 0 v₁))
        (gaussianReal 0 v),
      kolmogorovSmirnovDist_triangle ((P.map Y).conv (gaussianReal 0 v₁))
        (gaussianReal 0 v₁) (gaussianReal 0 v),
      kolmogorovSmirnovDist_triangle (gaussianReal 0 v₁) (gaussianReal 0 1) (gaussianReal 0 v)]
  have hterm2 : kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 v₁)) (gaussianReal 0 v₁) ≤
      (1 / 3 : ℝ) * (|δ₀| + 1 / (n : ℝ)) * θSum ^ 2 := by
    rw [hv₁_eq]
    have hmix := kolmogorovSmirnovDist_conv_gaussianReal_le_of_integral_eq_zero hY2 hYmean hσ₁_pos
    have hYsq : ∫ ω, Y ω ^ 2 ∂P = θSum ^ 2 * ∫ ω, Xbar ω ^ 2 ∂P := by
      simp_rw [Y, mul_pow]; exact integral_const_mul _ _
    have hden_ge : (3 : ℝ) ≤ 2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ₁ ^ 2 := by
      rw [hσ₁_sq]; nlinarith [four_le_sqrt_two_pi_exp_one]
    calc kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩))
            (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
        ≤ (∫ ω, Y ω ^ 2 ∂P) / (2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ₁ ^ 2) := hmix
      _ ≤ (∫ ω, Y ω ^ 2 ∂P) / 3 :=
          div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num) hden_ge
      _ = (1 / 3 : ℝ) * (∫ ω, Xbar ω ^ 2 ∂P) * θSum ^ 2 := by rw [hYsq]; ring
      _ ≤ (1 / 3 : ℝ) * (|δ₀| + 1 / (n : ℝ)) * θSum ^ 2 := by nlinarith [sq_nonneg θSum]
  have hterm3 : kolmogorovSmirnovDist (gaussianReal 0 v₁) (gaussianReal 0 1) ≤
      (2 / 3 : ℝ) * (1 / (n : ℝ)) * θSum ^ 2 := by
    have hv_one : (1 : ℝ≥0) = ⟨1, zero_le_one⟩ := rfl
    rw [hv_one]
    have h := kolmogorovSmirnovDist_gaussianReal_zero_le_two_thirds_variance_diff
      hσ₁Sq_pos.le zero_le_one (by positivity)
    rw [max_eq_right hσ₁Sq_le1, div_one] at h
    refine h.trans_eq ?_
    have hsub : |σ₁Sq - 1| = θSum ^ 2 / (n : ℝ) := by
      dsimp only [σ₁Sq]
      rw [show 1 - θSum ^ 2 / (n : ℝ) - 1 = -(θSum ^ 2 / (n : ℝ)) by ring, abs_neg,
        abs_of_nonneg (div_nonneg (sq_nonneg θSum) hn_pos.le)]
    rw [hsub]; ring
  have hterm4 : kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 v) ≤
      (2 / 3 : ℝ) * |δ₀| * θSum ^ 2 + (2 / 3 : ℝ) * |δ₀| := by
    have hv_one : (1 : ℝ≥0) = ⟨1, zero_le_one⟩ := rfl
    rw [hv_one]
    have h := kolmogorovSmirnovDist_gaussianReal_zero_le_two_thirds_variance_diff
      zero_le_one (variance_nonneg Z P) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have hdiff : |1 - σSq| ≤ |δ₀| * θSum ^ 2 + |δ₀| := by
      rw [hσSq_eq, show 1 - (1 - δ₀ + δ₀ * θSum ^ 2) = δ₀ * (1 - θSum ^ 2) by ring, abs_mul]
      have h1 : |1 - θSum ^ 2| ≤ θSum ^ 2 + 1 := by
        have := abs_sub (1 : ℝ) (θSum ^ 2)
        rw [abs_one, abs_of_nonneg (sq_nonneg θSum)] at this; linarith
      nlinarith [abs_nonneg δ₀]
    calc kolmogorovSmirnovDist (gaussianReal 0 ⟨1, zero_le_one⟩) (gaussianReal 0 v)
        ≤ (2 / 3 : ℝ) * |1 - σSq| / max 1 σSq := h
      _ ≤ (2 / 3 : ℝ) * |1 - σSq| := div_le_self (by positivity) (le_max_left _ _)
      _ ≤ (2 / 3 : ℝ) * |δ₀| * θSum ^ 2 + (2 / 3 : ℝ) * |δ₀| := by linarith
  -- Permutation disintegration + pointwise Bolthausen–Chen–Fang bound
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  let κ : Ω → Measure ℝ := fun ω ↦
    (Equiv.Perm.uniformMeasure (Fin n)).map fun π ↦ ∑ i : Fin n, θ i * X (π i) ω
  have hks_aem : AEStronglyMeasurable
      (fun ω ↦ kolmogorovSmirnovDist (κ ω) (gaussianReal (Y ω) v₁)) P :=
    (aemeasurable_kolmogorovSmirnovDist_of_rat
      (fun q ↦ (integrable_cdf_vecPerm hmeas θ q).aestronglyMeasurable.aemeasurable)
      (fun q ↦ aemeasurable_cdf_gaussianReal_shift
        hY2.aestronglyMeasurable.aemeasurable v₁ q)).aestronglyMeasurable
  have hdisint := kolmogorovSmirnovDist_le_integral_gaussianReal_of_cdf_eq_integral v₁
    hY2.aestronglyMeasurable.aemeasurable
    (fun x ↦ cdf_vecLinear_eq_integral_perm hmeas hExch θ x)
    (fun x ↦ integrable_cdf_vecPerm hmeas θ x) hks_aem
  set sLo : ℝ := Real.sqrt (79 / 100 : ℝ) * σ₁
  let errTerm : Ω → ℝ := fun ω ↦
    ((n : ℝ) / ((n : ℝ) - 1)) * |(1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - 1| +
      ((n : ℝ) / ((n : ℝ) - 1)) * Xbar ω ^ 2 + 1 / ((n : ℝ) - 1)
  have hint_osc : Integrable (fun ω ↦ |(1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - 1|) P :=
    (((integrable_finsetSum Finset.univ fun j _ ↦ (hX2 j).integrable_sq).const_mul _).sub
      (integrable_const 1)).abs
  have hint_err : Integrable errTerm P :=
    ((hint_osc.const_mul _).add (hXbar2.integrable_sq.const_mul _)).add (integrable_const _)
  have hint_Xcub : Integrable (fun ω ↦ ∑ j : Fin n, |X j ω| ^ 3) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_abs_cube_of_memLp_three (hX3 j)
  have hint_ks : Integrable (fun ω ↦ kolmogorovSmirnovDist (κ ω) (gaussianReal (Y ω) v₁)) P :=
    (integrable_const (1 : ℝ)).mono' hks_aem (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)]
      exact kolmogorovSmirnovDist_le_one _ _)
  have hint_err_val : ∫ ω, errTerm ω ∂P ≤
      ((n : ℝ) / ((n : ℝ) - 1)) * osc + ((n : ℝ) / ((n : ℝ) - 1)) * |δ₀| + 2 / ((n : ℝ) - 1) := by
    have hosc_int : ∫ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - 1| ∂P = osc :=
      (vecOsc_eq_of_sq_eq_one hn hsq).symm
    have h12 : Integrable (fun ω ↦ ((n : ℝ) / ((n : ℝ) - 1)) *
        |(1 / (n : ℝ)) * (∑ j : Fin n, X j ω ^ 2) - 1| +
        ((n : ℝ) / ((n : ℝ) - 1)) * Xbar ω ^ 2) P :=
      (hint_osc.const_mul _).add (hXbar2.integrable_sq.const_mul _)
    dsimp only [errTerm]
    rw [integral_add h12 (integrable_const _),
      integral_add (hint_osc.const_mul _) (hXbar2.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hosc_int]
    have hmul := mul_le_mul_of_nonneg_left hXbar_sq_le (div_nonneg hn_pos.le hn1_pos.le)
    have hsimp : ((n : ℝ) / ((n : ℝ) - 1)) * (1 / (n : ℝ)) = 1 / ((n : ℝ) - 1) := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    rw [mul_add, hsimp] at hmul
    linarith only [hmul, show 1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 1) = 2 / ((n : ℝ) - 1) by ring]
  have hint_cub_val : ∫ ω, (∑ j : Fin n, |X j ω| ^ 3) ∂P = (n : ℝ) * K := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_abs_cube_of_memLp_three (hX3 j),
      Finset.sum_congr rfl fun j _ ↦ hXi_cube j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hterm1 : kolmogorovSmirnovDist (P.map Z) ((P.map Y).conv (gaussianReal 0 v₁)) ≤
      (100 / 21 : ℝ) * (((n : ℝ) / ((n : ℝ) - 1)) * osc +
        ((n : ℝ) / ((n : ℝ) - 1)) * |δ₀| + 2 / ((n : ℝ) - 1)) +
      4320 * K * ∑ i : Fin n, |θ i| ^ 3 := by
    have hint_rhs : Integrable (fun ω ↦ (100 / 21 : ℝ) * errTerm ω +
        (451 / ((n : ℝ) * sLo ^ 3)) * (∑ i : Fin n, |θc i| ^ 3) *
          ((3 / 2 : ℝ) * ∑ j : Fin n, |X j ω| ^ 3)) P :=
      (hint_err.const_mul _).add ((hint_Xcub.const_mul _).const_mul _)
    have hmono := integral_mono hint_ks hint_rhs fun ω ↦
      perm_ks_pointwise_le hn hθ rfl hσ₁Sq_pos (x := fun j ↦ X j ω)
    rw [integral_add (hint_err.const_mul _) ((hint_Xcub.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hint_cub_val] at hmono
    have hcub_final : (451 / ((n : ℝ) * sLo ^ 3)) * (∑ i : Fin n, |θc i| ^ 3) *
        ((3 / 2 : ℝ) * ((n : ℝ) * K)) ≤ 4320 * K * ∑ i : Fin n, |θ i| ^ 3 := by
      have hθ_bnd := sum_centered_cube_div_sigma_le (by omega) hθ hc_big.le
      have hrew : (451 / ((n : ℝ) * sLo ^ 3)) * (∑ i : Fin n, |θc i| ^ 3) *
          ((3 / 2 : ℝ) * ((n : ℝ) * K)) =
          (451 * (3 / 2 : ℝ) / (Real.sqrt (79 / 100 : ℝ)) ^ 3) *
            ((∑ i : Fin n, |θc i| ^ 3) / σ₁ ^ 3) * K := by
        dsimp only [sLo]; rw [mul_pow]; field_simp [hn_pos.ne', hσ₁_pos.ne']
      have h4320_const : (451 * (3 / 2 : ℝ) / (Real.sqrt (79 / 100 : ℝ)) ^ 3) * (17 / 4 : ℝ) ≤
          4320 := by
        have hs79_pos : 0 < Real.sqrt (79 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
        rw [show (451 * (3 / 2 : ℝ) / (Real.sqrt (79 / 100 : ℝ)) ^ 3) * (17 / 4 : ℝ) =
          (23001 / 8 : ℝ) / (Real.sqrt (79 / 100 : ℝ)) ^ 3 by ring,
          div_le_iff₀ (pow_pos hs79_pos 3)]
        have hsq : ((23001 / 8 : ℝ)) ^ 2 ≤ (4320 * (Real.sqrt (79 / 100 : ℝ)) ^ 3) ^ 2 := by
          rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul,
            Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq hsq (by positivity)
      rw [hrew]
      calc (451 * (3 / 2 : ℝ) / (Real.sqrt (79 / 100 : ℝ)) ^ 3) *
              ((∑ i : Fin n, |θc i| ^ 3) / σ₁ ^ 3) * K
          ≤ (451 * (3 / 2 : ℝ) / (Real.sqrt (79 / 100 : ℝ)) ^ 3) *
              ((17 / 4 : ℝ) * ∑ i : Fin n, |θ i| ^ 3) * K :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hθ_bnd (by positivity)) hK_nn
        _ = ((451 * (3 / 2 : ℝ) / (Real.sqrt (79 / 100 : ℝ)) ^ 3) * (17 / 4 : ℝ)) *
              (K * ∑ i : Fin n, |θ i| ^ 3) := by ring
        _ ≤ 4320 * (K * ∑ i : Fin n, |θ i| ^ 3) :=
            mul_le_mul_of_nonneg_right h4320_const (mul_nonneg hK_nn hθ3_nn)
        _ = 4320 * K * ∑ i : Fin n, |θ i| ^ 3 := by ring
    exact hdisint.trans (hmono.trans (by linarith only [hint_err_val, hcub_final]))
  have hfrac_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 4320 / 4319 := by
    rw [div_le_div_iff₀ hn1_pos (by norm_num)]; linarith
  have hosc_c : (100 / 21 : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) * osc ≤ 5 * osc := by
    nlinarith only [hfrac_le, vecOsc_nonneg hn P X]
  have hδ_c : (100 / 21 : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) * |δ₀| + (2 / 3 : ℝ) * |δ₀| ≤
      6 * |δ₀| := by nlinarith only [hfrac_le, abs_nonneg δ₀]
  have hn_c : (100 / 21 : ℝ) * (2 / ((n : ℝ) - 1)) ≤ 4320 / (n : ℝ) := by
    rw [show (100 / 21 : ℝ) * (2 / ((n : ℝ) - 1)) = (200 / 21 : ℝ) / ((n : ℝ) - 1) by ring,
      div_le_div_iff₀ hn1_pos hn_pos]; linarith only [hn_ge]
  linarith only [htri, hterm1, hterm2, hterm3, hterm4, hosc_c, hδ_c, hn_c]

/-- **Berry–Esseen bound for exchangeable random vectors** (with explicit constant `κ₁ = 4320`):
for `2 ≤ n`, an exchangeable random vector `X : Fin n → Ω → ℝ` with `AEMeasurable` coordinates,
`∫ X_0 = 0`, `∫ X_0^2 = 1`, `MemLp X_0 3 P`, and any unit vector `θ : Fin n → ℝ`
(`∑ i, θ i ^ 2 = 1`), setting `σ² := variance (∑ i, θ i * X i) P` and `δ₀ := ∫ X_0 * X_1 ∂P`,
```
d_K(∑ i, θ i * X i, N(0, σ²)) ≤
  5 * vecOsc hn P X + 6 * |δ₀| + 4320 / n + (|δ₀| + 1 / n) * (∑ i, θ i) ^ 2 +
    4320 * (∫ |X_0| ^ 3 ∂P) * ∑ i, |θ i| ^ 3.
``` -/
theorem exchangeable_vec_berry_esseen {n : ℕ} (hn : 2 ≤ n) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hExch : IsExchangeableVec P X)
    (hmean : ∫ ω, X ⟨0, by omega⟩ ω ∂P = 0)
    (hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1)
    (h3 : MemLp (X ⟨0, by omega⟩) 3 P)
    {θ : Fin n → ℝ} (hθ : ∑ i : Fin n, θ i ^ 2 = 1) :
    let σSq : ℝ := variance (fun ω ↦ ∑ i : Fin n, θ i * X i ω) P
    let δ₀ : ℝ := ∫ ω, X ⟨0, by omega⟩ ω * X ⟨1, by omega⟩ ω ∂P
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ ∑ i : Fin n, θ i * X i ω))
        (gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩) ≤
      5 * vecOsc hn P X + 6 * |δ₀| + 4320 / (n : ℝ) +
        (|δ₀| + 1 / (n : ℝ)) * (∑ i : Fin n, θ i) ^ 2 +
        4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * ∑ i : Fin n, |θ i| ^ 3 := by
  intro σSq δ₀
  let i0 : Fin n := ⟨0, by omega⟩
  let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin n, θ i * X i ω
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hosc_nn : 0 ≤ vecOsc hn P X := vecOsc_nonneg hn P X
  have hK_nn : 0 ≤ ∫ ω, |X i0 ω| ^ 3 ∂P := integral_nonneg fun _ ↦ by positivity
  have hθ3_nn : 0 ≤ ∑ i : Fin n, |θ i| ^ 3 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnn1 : 0 ≤ (|δ₀| + 1 / (n : ℝ)) * (∑ i : Fin n, θ i) ^ 2 := by positivity
  have hnn2 : 0 ≤ 4320 * (∫ ω, |X i0 ω| ^ 3 ∂P) * ∑ i : Fin n, |θ i| ^ 3 := by positivity
  have hks1 : kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩) ≤ 1 :=
    kolmogorovSmirnovDist_le_one _ _
  by_cases hn4320 : n < 4320
  · have h4320 : (1 : ℝ) ≤ 4320 / (n : ℝ) := by
      rw [one_le_div hn_pos]; exact_mod_cast hn4320.le
    exact hks1.trans (by linarith [abs_nonneg δ₀])
  push Not at hn4320
  by_cases hc_big : (545 / 1000 : ℝ) ≤ (∑ i : Fin n, θ i) ^ 2 / (n : ℝ)
  · have hX2 : ∀ i : Fin n, MemLp (X i) 2 P := fun i ↦
      ((hExch.identDistrib hmeas i i0).memLp_iff.mpr h3).mono_exponent (by norm_num)
    have hZ2 : MemLp Z 2 P := memLp_finsetSum Finset.univ fun i _ ↦ (hX2 i).const_mul (θ i)
    have hZmean : ∫ ω, Z ω ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ ((hX2 i).integrable one_le_two).const_mul (θ i)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [integral_const_mul, ((hExch.identDistrib hmeas i i0).integral_eq).trans hmean, mul_zero]
    have hcant := kolmogorovSmirnovDist_le_cantelli hZ2 hZmean
    have hterm : (545 / 1000 : ℝ) ≤ (|δ₀| + 1 / (n : ℝ)) * (∑ i : Fin n, θ i) ^ 2 := by
      have h1 : (1 / (n : ℝ)) * (∑ i : Fin n, θ i) ^ 2 = (∑ i : Fin n, θ i) ^ 2 / (n : ℝ) := by ring
      nlinarith [abs_nonneg δ₀, sq_nonneg (∑ i : Fin n, θ i)]
    exact hcant.trans (by linarith [abs_nonneg δ₀, show (0 : ℝ) ≤ 4320 / n by positivity])
  push Not at hc_big
  exact exchangeable_vec_berry_esseen_main hn4320 hmeas hExch hmean hsq h3 hθ hc_big

/-- **Partial-sum Berry–Esseen bound for exchangeable random vectors**: under the assumptions of
`exchangeable_vec_berry_esseen`, if `|δ₀| ≤ C / n` (`0 ≤ C`), then for every `1 ≤ k ≤ n`,
```
d_K((X_0 + ⋯ + X_{k-1}) / √k, N(0, 1)) ≤
  5 * vecOsc hn P X + (8 * C + 4320 + 1) * (k / n) + 4320 * (∫ |X_0| ^ 3 ∂P) / √k.
``` -/
theorem exchangeable_vec_partialSum_berry_esseen {n k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hExch : IsExchangeableVec P X)
    (hmean : ∫ ω, X ⟨0, by omega⟩ ω ∂P = 0)
    (hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1)
    (h3 : MemLp (X ⟨0, by omega⟩) 3 P)
    {C : ℝ} (hC : 0 ≤ C)
    (hδ : |∫ ω, X ⟨0, by omega⟩ ω * X ⟨1, by omega⟩ ω ∂P| ≤ C / (n : ℝ)) :
    kolmogorovSmirnovDist
        (P.map fun ω ↦ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), X i ω) /
          Real.sqrt (k : ℝ))
        (gaussianReal 0 1) ≤
      5 * vecOsc hn P X + (8 * C + 4320 + 1) * ((k : ℝ) / (n : ℝ)) +
        4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) / Real.sqrt (k : ℝ) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < k)
  have hScard : S.card = k := by
    have hbij : S.card = Fintype.card (Fin k) :=
      Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    simpa using hbij
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  let θ : Fin n → ℝ := fun i ↦ if i.1 < k then 1 / Real.sqrt (k : ℝ) else 0
  have hθ_sq : ∑ i : Fin n, θ i ^ 2 = 1 := by
    have hpt : ∀ i : Fin n, θ i ^ 2 = if i.1 < k then (1 / (k : ℝ)) else 0 := fun i ↦ by
      dsimp only [θ]; split_ifs
      · rw [one_div_pow, Real.sq_sqrt hk_pos.le]
      · simp
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, ← Finset.sum_filter]
    change ∑ _i ∈ S, (1 / (k : ℝ)) = 1
    rw [Finset.sum_const, hScard, nsmul_eq_mul]; field_simp [hk_pos.ne']
  have hθ_sum : (∑ i : Fin n, θ i) ^ 2 = (k : ℝ) := by
    have h1 : ∑ i : Fin n, θ i = (k : ℝ) / Real.sqrt (k : ℝ) := by
      rw [show (∑ i : Fin n, θ i) = ∑ _i ∈ S, (1 / Real.sqrt (k : ℝ)) by
          rw [← Finset.sum_filter], Finset.sum_const, hScard, nsmul_eq_mul]; ring
    rw [h1, div_pow, Real.sq_sqrt hk_pos.le]; field_simp [hk_pos.ne']
  have hθ_cube : ∑ i : Fin n, |θ i| ^ 3 = 1 / Real.sqrt (k : ℝ) := by
    have hpt : ∀ i : Fin n, |θ i| ^ 3 =
        if i.1 < k then (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) else 0 := fun i ↦ by
      dsimp only [θ]; split_ifs
      · rw [abs_of_pos (by positivity), one_div_pow, show (Real.sqrt (k : ℝ)) ^ 3 =
          (Real.sqrt (k : ℝ)) ^ 2 * Real.sqrt (k : ℝ) by ring, Real.sq_sqrt hk_pos.le]
      · simp
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, ← Finset.sum_filter]
    change ∑ _i ∈ S, (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) = 1 / Real.sqrt (k : ℝ)
    rw [Finset.sum_const, hScard, nsmul_eq_mul]; field_simp [hk_pos.ne', hsk_pos.ne']
  have hlin_eq : (fun ω ↦ ∑ i : Fin n, θ i * X i ω) =
      fun ω ↦ (∑ i ∈ S, X i ω) / Real.sqrt (k : ℝ) := funext fun ω ↦ by
    have hpt : ∀ i : Fin n, θ i * X i ω = if i.1 < k then (1 / Real.sqrt (k : ℝ)) * X i ω else 0 :=
      fun i ↦ by dsimp only [θ]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, ← Finset.sum_filter]
    change ∑ i ∈ S, (1 / Real.sqrt (k : ℝ)) * X i ω = _
    rw [← Finset.mul_sum]; ring
  let δ₀ : ℝ := ∫ ω, X ⟨0, by omega⟩ ω * X ⟨1, by omega⟩ ω ∂P
  let W : Ω → ℝ := fun ω ↦ (∑ i ∈ S, X i ω) / Real.sqrt (k : ℝ)
  let σSq : ℝ := variance W P
  have hσSq_eq : σSq = 1 + ((k : ℝ) - 1) * δ₀ := by
    have hv := exchangeable_vec_variance_eq hn hmeas hExch hmean hsq
      (h3.mono_exponent (by norm_num)) θ
    rw [hlin_eq, hθ_sq, mul_one, hθ_sum] at hv; dsimp only [σSq, W, δ₀]; linarith
  have hmain := exchangeable_vec_berry_esseen hn hmeas hExch hmean hsq h3 hθ_sq
  dsimp only at hmain
  rw [hlin_eq, hθ_sum, hθ_cube] at hmain
  have hvar_diff : kolmogorovSmirnovDist
      (gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩) (gaussianReal 0 1) ≤ (k : ℝ) * |δ₀| := by
    have hv1 : (1 : ℝ≥0) = ⟨1, zero_le_one⟩ := rfl
    rw [hv1]
    have h := kolmogorovSmirnovDist_gaussianReal_zero_le_variance_diff
      (variance_nonneg W P) zero_le_one (lt_of_lt_of_le zero_lt_one (le_max_right σSq 1))
    have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    calc kolmogorovSmirnovDist (gaussianReal 0 ⟨σSq, variance_nonneg W P⟩)
            (gaussianReal 0 ⟨1, zero_le_one⟩)
        ≤ |σSq - 1| / max σSq 1 := h
      _ ≤ |σSq - 1| := div_le_self (abs_nonneg _) (le_max_right σSq 1)
      _ = ((k : ℝ) - 1) * |δ₀| := by
          rw [hσSq_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith)]
      _ ≤ (k : ℝ) * |δ₀| := by nlinarith [abs_nonneg δ₀]
  have htri := kolmogorovSmirnovDist_triangle (P.map W)
    (gaussianReal 0 ⟨σSq, variance_nonneg W P⟩) (gaussianReal 0 1)
  have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hδ_tot : 6 * |δ₀| + |δ₀| * (k : ℝ) + (k : ℝ) * |δ₀| ≤ 8 * C * ((k : ℝ) / (n : ℝ)) := by
    have h1 : (2 * (k : ℝ) + 6) * |δ₀| ≤ (8 * (k : ℝ)) * (C / (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left hδ (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hC hn_pos.le))
    linarith [show (8 * (k : ℝ)) * (C / (n : ℝ)) = 8 * C * ((k : ℝ) / (n : ℝ)) by ring]
  have hn_tot : 4320 / (n : ℝ) + (1 / (n : ℝ)) * (k : ℝ) ≤
      (4320 + 1 : ℝ) * ((k : ℝ) / (n : ℝ)) := by
    have h1 : 4320 / (n : ℝ) ≤ 4320 * ((k : ℝ) / (n : ℝ)) := by
      rw [show 4320 * ((k : ℝ) / (n : ℝ)) = (4320 * (k : ℝ)) / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith [show (1 / (n : ℝ)) * (k : ℝ) = (k : ℝ) / (n : ℝ) by ring]
  have hcub_eq : 4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * (1 / Real.sqrt (k : ℝ)) =
      4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) / Real.sqrt (k : ℝ) := by ring
  change kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) ≤ _
  change kolmogorovSmirnovDist (P.map W) (gaussianReal 0 ⟨σSq, variance_nonneg W P⟩) ≤
    5 * vecOsc hn P X + 6 * |δ₀| + 4320 / (n : ℝ) + (|δ₀| + 1 / (n : ℝ)) * (k : ℝ) +
      4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * (1 / Real.sqrt (k : ℝ)) at hmain
  linarith

/-- **Fourth-moment Berry–Esseen bound for exchangeable isotropic random vectors**: for `2 ≤ n`, an
exchangeable and isotropic random vector `X : Fin n → Ω → ℝ` with `AEMeasurable` coordinates and
`MemLp X_0 4 P`, and any unit vector `θ : Fin n → ℝ` (`∑ i, θ i ^ 2 = 1`), setting
`τ := n * |∫ X_0^2 * X_1^2 ∂P - 1|`,
```
d_K(∑ i, θ i * X i, N(0, 1)) ≤
  (5 * √τ + 5 * √(∫ X_0^4 ∂P) + 4320) / √n + (1 / n) * (∑ i, θ i) ^ 2 +
    2 * 4320 * (∫ |X_0| ^ 3 ∂P) * ∑ i, |θ i| ^ 3.
``` -/
theorem isotropic_vec_berry_esseen {n : ℕ} (hn : 2 ≤ n) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hExch : IsExchangeableVec P X) (hIso : IsIsotropicVec P X)
    (h4 : MemLp (X ⟨0, by omega⟩) 4 P) {θ : Fin n → ℝ} (hθ : ∑ i : Fin n, θ i ^ 2 = 1) :
    let τ : ℝ := (n : ℝ) * |∫ ω, X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P - 1|
    kolmogorovSmirnovDist (P.map fun ω ↦ ∑ i : Fin n, θ i * X i ω) (gaussianReal 0 1) ≤
      (5 * Real.sqrt τ + 5 * Real.sqrt (∫ ω, X ⟨0, by omega⟩ ω ^ 4 ∂P) + 4320) /
          Real.sqrt (n : ℝ) +
        (1 / (n : ℝ)) * (∑ i : Fin n, θ i) ^ 2 +
        2 * 4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * ∑ i : Fin n, |θ i| ^ 3 := by
  intro τ
  obtain ⟨hIso2, hIso_mean, hIso_sq, hIso_off⟩ := isIsotropicVec_iff.mp hIso
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmean : ∫ ω, X ⟨0, by omega⟩ ω ∂P = 0 := hIso_mean ⟨0, by omega⟩
  have hsq : ∫ ω, X ⟨0, by omega⟩ ω ^ 2 ∂P = 1 := hIso_sq ⟨0, by omega⟩
  have hδ0 : ∫ ω, X ⟨0, by omega⟩ ω * X ⟨1, by omega⟩ ω ∂P = 0 :=
    hIso_off ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  have h3 : MemLp (X ⟨0, by omega⟩) 3 P := h4.mono_exponent (by norm_num)
  have hvar_sum : variance (fun ω ↦ ∑ i : Fin n, θ i * X i ω) P = 1 := by
    have hv := exchangeable_vec_variance_eq hn hmeas hExch hmean hsq (hIso2 ⟨0, by omega⟩) θ
    rw [hδ0, sub_zero, hθ, mul_one, zero_mul, add_zero] at hv; exact hv
  have hmain := exchangeable_vec_berry_esseen hn hmeas hExch hmean hsq h3 hθ
  dsimp only at hmain
  rw [hδ0, abs_zero, mul_zero, add_zero, zero_add,
    show (⟨variance (fun ω ↦ ∑ i : Fin n, θ i * X i ω) P, variance_nonneg _ _⟩ : ℝ≥0) = 1 from
      NNReal.eq hvar_sum] at hmain
  have hosc := vecOsc_le_of_fourth_moment_variance hn hmeas hExch hmean
    (hIso.variance_eq_one ⟨0, by omega⟩) h4
  have hτ_div : Real.sqrt |∫ ω, X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P - 1| =
      Real.sqrt τ / Real.sqrt (n : ℝ) := by
    dsimp only [τ]; rw [Real.sqrt_mul hn_pos.le, mul_div_cancel_left₀ _ hsn_pos.ne']
  have hn_le_sn : 4320 / (n : ℝ) ≤ 4320 / Real.sqrt (n : ℝ) := by
    refine div_le_div_of_nonneg_left (by norm_num) hsn_pos ?_
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
    nlinarith [Real.sq_sqrt hn_pos.le]
  have hcub_le : 4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * ∑ i : Fin n, |θ i| ^ 3 ≤
      2 * 4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * ∑ i : Fin n, |θ i| ^ 3 := by
    have hK_nn : 0 ≤ ∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P := integral_nonneg fun _ ↦ by positivity
    have hθ3_nn : 0 ≤ ∑ i : Fin n, |θ i| ^ 3 := Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith
  rw [hτ_div] at hosc
  calc kolmogorovSmirnovDist (P.map fun ω ↦ ∑ i : Fin n, θ i * X i ω) (gaussianReal 0 1)
      ≤ 5 * vecOsc hn P X + 4320 / (n : ℝ) + (1 / (n : ℝ)) * (∑ i : Fin n, θ i) ^ 2 +
          4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * ∑ i : Fin n, |θ i| ^ 3 := hmain
    _ ≤ 5 * (Real.sqrt τ / Real.sqrt (n : ℝ) +
            Real.sqrt (∫ ω, X ⟨0, by omega⟩ ω ^ 4 ∂P) / Real.sqrt (n : ℝ)) +
          4320 / Real.sqrt (n : ℝ) + (1 / (n : ℝ)) * (∑ i : Fin n, θ i) ^ 2 +
          2 * 4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * ∑ i : Fin n, |θ i| ^ 3 := by
        linarith
    _ = (5 * Real.sqrt τ + 5 * Real.sqrt (∫ ω, X ⟨0, by omega⟩ ω ^ 4 ∂P) + 4320) /
            Real.sqrt (n : ℝ) +
          (1 / (n : ℝ)) * (∑ i : Fin n, θ i) ^ 2 +
          2 * 4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * ∑ i : Fin n, |θ i| ^ 3 := by ring

/-- Concrete nontrivial non-vacuity witness on `Fin 4 → Bool` with uniform i.i.d. Rademacher
coordinates, simultaneously instantiating `exchangeable_vec_berry_esseen`,
`exchangeable_vec_partialSum_berry_esseen`, and `isotropic_vec_berry_esseen`. -/
theorem exists_exchangeable_vec_berry_esseen_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 4 → Ω → ℝ) (θ : Fin 4 → ℝ),
      (∀ i : Fin 4, AEMeasurable (X i) P) ∧
      IsExchangeableVec P X ∧ IsIsotropicVec P X ∧
      MemLp (X ⟨0, by omega⟩) 4 P ∧
      (∑ i : Fin 4, θ i ^ 2 = 1) ∧
      kolmogorovSmirnovDist (P.map fun ω ↦ ∑ i : Fin 4, θ i * X i ω) (gaussianReal 0 1) ≤
        5 * vecOsc (by omega : 2 ≤ 4) P X + 4320 / (4 : ℝ) +
          (1 / (4 : ℝ)) * (∑ i : Fin 4, θ i) ^ 2 +
          4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * ∑ i : Fin 4, |θ i| ^ 3 ∧
      kolmogorovSmirnovDist
          (P.map fun ω ↦ (∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.1 < 2), X i ω) /
            Real.sqrt (2 : ℝ))
          (gaussianReal 0 1) ≤
        5 * vecOsc (by omega : 2 ≤ 4) P X + (4320 + 1 : ℝ) * ((2 : ℝ) / (4 : ℝ)) +
          4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) / Real.sqrt (2 : ℝ) ∧
      kolmogorovSmirnovDist (P.map fun ω ↦ ∑ i : Fin 4, θ i * X i ω) (gaussianReal 0 1) ≤
        (5 * Real.sqrt ((4 : ℝ) * |∫ ω, X ⟨0, by omega⟩ ω ^ 2 * X ⟨1, by omega⟩ ω ^ 2 ∂P - 1|) +
          5 * Real.sqrt (∫ ω, X ⟨0, by omega⟩ ω ^ 4 ∂P) + 4320) / Real.sqrt (4 : ℝ) +
          (1 / (4 : ℝ)) * (∑ i : Fin 4, θ i) ^ 2 +
          2 * 4320 * (∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) * ∑ i : Fin 4, |θ i| ^ 3 := by
  let P : Measure (Fin 4 → Bool) := uniformOn Set.univ
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let X : Fin 4 → (Fin 4 → Bool) → ℝ := fun i ω ↦ radSign (ω i)
  let θ : Fin 4 → ℝ := fun _ ↦ 1 / 2
  have hmeas : ∀ i : Fin 4, AEMeasurable (X i) P := fun _ ↦ Measurable.of_discrete.aemeasurable
  have hExch : IsExchangeableVec P X := by
    rw [isExchangeableVec_iff]; intro π
    let e := Equiv.arrowCongr π.symm (Equiv.refl Bool)
    have hmp : MeasurePreserving e P P := by
      simpa only [Finset.coe_univ] using
        measurePreserving_uniformOn_equiv (Finset.univ : Finset (Fin 4 → Bool)) e (fun _ ↦ by simp)
    rw [show (fun ω (i : Fin 4) ↦ X (π i) ω) = (fun ω (i : Fin 4) ↦ X i ω) ∘ e by
        funext ω i; simp [X, e],
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmp.map_eq]
  have hflip : ∀ (i : Fin 4) (g : (Fin 4 → Bool) → ℝ),
      (∀ v, g (Function.update v i (!v i)) = -g v) → ∫ v, g v ∂P = 0 := fun i g hg ↦ by
    classical
    let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
      ⟨fun v ↦ Function.update v i (!v i), fun v ↦ Function.update v i (!v i),
        fun v ↦ by ext k; by_cases hk : k = i <;> simp [hk],
        fun v ↦ by ext k; by_cases hk : k = i <;> simp [hk]⟩
    have hmp : MeasurePreserving flip P P := by
      simpa only [Finset.coe_univ] using
        measurePreserving_uniformOn_equiv Finset.univ flip (fun _ ↦ by simp)
    have h := (integral_map (μ := P) Measurable.of_discrete.aemeasurable (f := g)
      Measurable.of_discrete.aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])
    rw [show (fun v ↦ g (flip v)) = fun v ↦ -g v from funext hg, integral_neg] at h; linarith
  have hIso : IsIsotropicVec P X := isIsotropicVec_iff.mpr
    ⟨fun _ ↦ MemLp.of_discrete, fun i ↦ hflip i (X i) (fun _ ↦ by simp [X]), fun _ ↦ by simp [X],
      fun i j hij ↦ hflip i (fun v ↦ X i v * X j v)
        (fun _ ↦ by simp [X, Function.update_of_ne hij.symm])⟩
  obtain ⟨hIso2, hIso_mean, hIso_sq, hIso_off⟩ := isIsotropicVec_iff.mp hIso
  have h4 : MemLp (X ⟨0, by omega⟩) 4 P := MemLp.of_discrete
  have hθ : ∑ i : Fin 4, θ i ^ 2 = 1 := by simp [θ]; norm_num
  have hδ0 : ∫ ω, X ⟨0, by omega⟩ ω * X ⟨1, by omega⟩ ω ∂P = 0 := hIso_off _ _ (by decide)
  have hvar1 : variance (fun ω ↦ ∑ i : Fin 4, θ i * X i ω) P = 1 := by
    have hv := exchangeable_vec_variance_eq (by omega : 2 ≤ 4) hmeas hExch (hIso_mean _)
      (hIso_sq _) (hIso2 _) θ
    rw [hδ0, sub_zero, hθ, mul_one, zero_mul, add_zero] at hv; exact hv
  have h1 := exchangeable_vec_berry_esseen (by omega : 2 ≤ 4) hmeas hExch (hIso_mean _)
    (hIso_sq _) (h4.mono_exponent (by norm_num)) hθ
  dsimp only at h1
  rw [hδ0, abs_zero, mul_zero, add_zero, zero_add,
    show (⟨variance (fun ω ↦ ∑ i : Fin 4, θ i * X i ω) P, variance_nonneg _ _⟩ : ℝ≥0) = 1 from
      NNReal.eq hvar1] at h1
  have h2 := exchangeable_vec_partialSum_berry_esseen (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
    (by omega : 2 ≤ 4) hmeas hExch (hIso_mean _) (hIso_sq _)
    (h4.mono_exponent (by norm_num)) le_rfl (by rw [hδ0, abs_zero, zero_div])
  exact ⟨Fin 4 → Bool, inferInstance, P, hP, X, θ, hmeas, hExch, hIso, h4, hθ, h1,
    by simpa only [mul_zero, zero_add, Nat.cast_ofNat] using h2,
    isotropic_vec_berry_esseen (by omega : 2 ≤ 4) hmeas hExch hIso h4 hθ⟩

end MainTheorems

end Papers.arxiv_2205_00708

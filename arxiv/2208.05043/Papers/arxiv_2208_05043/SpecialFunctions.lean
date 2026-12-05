module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quinn T. Kolt, Steven J. Kilner, David L.
   Farnsworth, "A table of Legendre-transformation pairs with methodologies for construction,
   authentication, and approximation of pairs", arXiv:2208.05043 (v1),
   https://arxiv.org/abs/2208.05043. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.LambertWm1
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Papers.arxiv_2208_05043.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special-Function Legendre-Transformation Pairs

Formalizes Entries `V.1`–`V.15` of Table 1, Part V (*Special Functions*) in Quinn T. Kolt,
Steven J. Kilner, and David L. Farnsworth, *"A table of Legendre-transformation pairs with
methodologies for construction, authentication, and approximation of pairs"* (`arXiv:2208.05043v1`).

## Main declarations

* Entries `V.1`–`V.4`: `isLegendrePairOn_erf_{Iio,Ioi}`, `erfc_eq_integral_Ioi`,
  `isLegendrePairOn_erfc_{Iio,Ioi}`, `isLegendrePairOn_erfInv_Ioo_{neg,pos}`, `erfcInv`,
  `isLegendrePairOn_erfcInv_Ioo_{left,right}`.
* Entries `V.5`–`V.7`: `standardNormalCDF`, `standardNormalCDF_eq_one_sub_gaussianQ`,
  `standardNormalCDF_eq_cdf`, `isLegendrePairOn_standardNormalCDF_{Iio,Ioi}`,
  `isLegendrePairOn_gaussianQ_{Iio,Ioi}`, `standardNormalQuantile`,
  `isLegendrePairOn_standardNormalQuantile_Ioo_{left,right}`.
* Entries `V.8`–`V.10`: `cauchyCDF`, `cauchyCDF_eq_half_add_inv_pi_mul_arctan`,
  `isLegendrePairOn_cauchyCDF_{Iio,Ioi}`, `studentT2CDF`, `studentT2CDF_eq_closed_form`,
  `studentT2CDF_one_ne_source_erratum`, `isLegendrePairOn_studentT2CDF_{Iio,Ioi}`, `betaReal`,
  `studentTCDF`, `isLegendrePairOn_studentTCDF_{Iio,Ioi}`.
* Entries `V.11`–`V.13`: `isLegendrePairOn_cauchyExpIntegral_{Iio,Ioo,Ioi}`,
  `isLegendrePairOn_pvLogIntegral_{Ioo,Ioi}`, `pvLogIntegral_dual_eq_sub_cauchyExpIntegral`,
  `isLegendrePairOn_logIntegral_Ioi`, `logIntegral_dual_eq_sub_{cauchyExpIntegral,pvLogIntegral}`.
* Entries `V.14`–`V.15`: `ellipticF`, `isLegendrePairOn_ellipticF`, `ellipticE`,
  `isLegendrePairOn_ellipticE`.

## Source correspondence

Table 1, Part V: Entries `V.1`–`V.15` correspond in order to the declarations
listed above for `erf`, `erfc`, `erfInv`, `erfcInv`, `Φ`, `Q`, `Φ⁻¹`, Cauchy CDF, Student's `t`
(`ν = 2` and `ν > 0`), `Ei`, `li`, `Li`, `F(x; k)`, and `E(x; k)`.

## Formalization Notes

* Entry `V.9` prints `\frac{1}{2} + \frac{\sqrt{2} x}{4}(1 + x^2)^{-1/2}`
  for the Student's `t` (`\nu = 2`) CDF, omitting `/ 2` inside the radical; the true CDF is
  `\frac{1}{2} + \frac{\sqrt{2} x}{4}(1 + x^2 / 2)^{-1/2}`, matching the dual formula
  `\pm \frac{1}{2}((1 - 2 m^{2/3})^{3/2} \mp 1)`.
-/

public section
noncomputable section
open Filter MeasureTheory Topology
namespace Papers.arxiv_2208_05043.LegendreTransform
/-! ### Private Symmetry and Calculus Helpers -/
private lemma preimage_neg_Ioi (a : ℝ) : Neg.neg ⁻¹' Set.Ioi a = Set.Iio (-a) := by ext x; simp
private lemma preimage_neg_Iio (a : ℝ) : Neg.neg ⁻¹' Set.Iio a = Set.Ioi (-a) := by ext x; simp
private lemma preimage_neg_Ioo (a b : ℝ) : Neg.neg ⁻¹' Set.Ioo a b = Set.Ioo (-b) (-a) := by
  ext x; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
private lemma preimage_one_sub_Ioo (a b : ℝ) :
    (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Ioo a b = Set.Ioo (1 - b) (1 - a) := by
  ext x; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
private lemma IsLegendrePairOn.sub_const {f g : ℝ → ℝ} {U V : Set ℝ} (h : IsLegendrePairOn f g U V)
    (c : ℝ) : IsLegendrePairOn (fun x ↦ f x - c) (fun m ↦ g m + c) U V :=
  IsLegendrePairOn.of_hasDerivAt (fun _ hx ↦ (h.hasDerivAt hx).sub_const c) h.bijOn_deriv
    fun _ hx ↦ by linarith [h.dual_deriv_eq hx]
private lemma IsLegendrePairOn.const_sub {f g : ℝ → ℝ} {U V : Set ℝ} (h : IsLegendrePairOn f g U V)
    (c : ℝ) : IsLegendrePairOn (fun x ↦ c - f x) (fun m ↦ -g (-m) - c) U (Neg.neg ⁻¹' V) :=
  IsLegendrePairOn.of_hasDerivAt (f' := fun x ↦ -deriv f x)
    (fun _ hx ↦ (h.hasDerivAt hx).const_sub c)
    ⟨fun _ hx ↦ by simpa using h.bijOn_deriv.mapsTo hx,
      fun _ hx _ hy hxy ↦ h.bijOn_deriv.injOn hx hy (neg_injective hxy), fun _ hm ↦ by
        obtain ⟨x, hx, hfx⟩ := h.bijOn_deriv.surjOn hm; exact ⟨x, hx, by simp [hfx]⟩⟩
    fun _ hx ↦ by simp only [neg_neg]; linarith [h.dual_deriv_eq hx]
private lemma IsLegendrePairOn.comp_const_sub {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (c : ℝ) :
    IsLegendrePairOn (fun x ↦ f (c - x)) (fun m ↦ c * m + g (-m))
      ((fun x ↦ c - x) ⁻¹' U) (Neg.neg ⁻¹' V) :=
  IsLegendrePairOn.of_hasDerivAt (f' := fun x ↦ -deriv f (c - x))
    (fun x hx ↦ ((h.hasDerivAt hx).comp x ((hasDerivAt_id' x).const_sub c)).congr_deriv (by ring))
    ⟨fun _ hx ↦ by simpa using h.bijOn_deriv.mapsTo hx,
      fun _ hx _ hy hxy ↦ sub_right_injective (h.bijOn_deriv.injOn hx hy (neg_injective hxy)),
      fun _ hm ↦ by
        obtain ⟨y, hy, hfy⟩ := h.bijOn_deriv.surjOn hm
        exact ⟨c - y, by simpa using hy, by simp [hfy]⟩⟩
    fun _ hx ↦ by have hd := h.dual_deriv_eq hx; simp only [neg_neg, hd]; ring
private lemma IsLegendrePairOn.neg_comp_neg {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) :
    IsLegendrePairOn (fun x ↦ -f (-x)) (fun m ↦ -g m) (Neg.neg ⁻¹' U) V :=
  IsLegendrePairOn.of_hasDerivAt (f' := fun x ↦ deriv f (-x))
    (fun x hx ↦ ((h.hasDerivAt hx).comp x (hasDerivAt_neg x)).neg.congr_deriv (by ring))
    ⟨fun _ hx ↦ h.bijOn_deriv.mapsTo hx,
      fun _ hx _ hy hxy ↦ neg_injective (h.bijOn_deriv.injOn hx hy hxy), fun _ hm ↦ by
        obtain ⟨y, hy, hfy⟩ := h.bijOn_deriv.surjOn hm
        exact ⟨-y, by simpa using hy, by simp [hfy]⟩⟩
    fun _ hx ↦ by linarith [h.dual_deriv_eq hx]
private lemma IsLegendrePairOn.one_sub_comp_neg {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) :
    IsLegendrePairOn (fun x ↦ 1 - f (-x)) (fun m ↦ -g m - 1) (Neg.neg ⁻¹' U) V := by
  have h1 := h.neg_comp_neg.sub_const (-1)
  rw [show (fun x ↦ -f (-x) - -1) = fun x ↦ 1 - f (-x) from funext fun x ↦ by ring] at h1
  exact h1.congr_dual fun m _ ↦ by ring
private lemma hasDerivAt_integral_Iic_continuous {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : ∀ x : ℝ, IntegrableOn f (Set.Iic x)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∫ t in Set.Iic y, f t) (f x) x := by
  have hev : (fun y : ℝ ↦ ∫ t in Set.Iic y, f t) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (∫ t in Set.Iic (x - 1), f t) + ∫ t in (x - 1)..y, f t := by
    filter_upwards [Ioi_mem_nhds (sub_one_lt x)] with y hy
    rw [intervalIntegral.integral_of_le hy.le, ← Set.Iic_union_Ioc_eq_Iic hy.le, setIntegral_union
      (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (hf_int _)
      ((hf_int y).mono_set Set.Ioc_subset_Iic_self)]
  exact (((hasDerivAt_const x (∫ t in Set.Iic (x - 1), f t)).add
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable (x - 1) x)
      hf_cont.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      hf_cont.continuousAt)).congr_of_eventuallyEq hev).congr_deriv (zero_add _)
private lemma integrableOn_rpow_quad_Iic {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2)) (Set.Iic x) := by
  have hcont : Continuous fun t : ℝ ↦ (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2 / ν).rpow_const fun t ↦ Or.inl (by positivity)
  rw [← Set.Iic_union_Ioc_eq_Iic (min_le_right (-1) x), integrableOn_union]
  refine ⟨?_, hcont.integrableOn_Ioc⟩
  have hIoi := (integrableOn_Ioi_rpow_of_lt (a := -(ν + 1)) (c := 1) (by linarith) zero_lt_one)
    |>.const_mul (ν ^ ((ν + 1) / 2))
  have hIic_neg :
      IntegrableOn (fun t : ℝ ↦ ν ^ ((ν + 1) / 2) * (-t) ^ (-(ν + 1))) (Set.Iic (-1)) :=
    (IntegrableOn.comp_neg_Iio (f := fun t : ℝ ↦ ν ^ ((ν + 1) / 2) * t ^ (-(ν + 1))) (c := -1)
      (by rw [neg_neg]; exact hIoi)).congr_set_ae Iio_ae_eq_Iic.symm
  refine (hIic_neg.mono_set (Set.Iic_subset_Iic.mpr (min_le_left (-1) x))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have ht1 : 1 ≤ -t := by linarith [le_trans (Set.mem_Iic.mp ht) (min_le_left (-1) x)]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2)
    _ ≤ ((-t) ^ 2 / ν) ^ (-(ν + 1) / 2) := Real.rpow_le_rpow_of_nonpos
        (div_pos (sq_pos_of_pos (by linarith)) hν) (by rw [neg_sq]; linarith) (by linarith)
    _ = ν ^ ((ν + 1) / 2) * (-t) ^ (-(ν + 1)) := by
        rw [Real.div_rpow (sq_nonneg (-t)) hν.le, ← Real.rpow_natCast (-t) 2,
          ← Real.rpow_mul (by linarith)]; push_cast
        rw [show (2 : ℝ) * (-(ν + 1) / 2) = -(ν + 1) by ring,
          show -(ν + 1) / 2 = -((ν + 1) / 2) by ring, Real.rpow_neg hν.le, div_inv_eq_mul,
          mul_comm]

/-! ### Entries V.1–V.4: Error and Complementary Error Functions -/

/-- Entry V.1 (positive branch): `TauCeti.Real.erf` on `(0, ∞)` with slope domain `(0, 2 / √π)`. -/
theorem isLegendrePairOn_erf_Ioi :
    IsLegendrePairOn TauCeti.Real.erf
      (fun m ↦ m * √(-Real.log (√Real.pi * m / 2)) -
        TauCeti.Real.erf (√(-Real.log (√Real.pi * m / 2))))
      (Set.Ioi 0) (Set.Ioo 0 (2 / √Real.pi)) := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpos_log : ∀ {m : ℝ}, m ∈ Set.Ioo 0 (2 / √Real.pi) → 0 < -Real.log (√Real.pi * m / 2) :=
    fun hm ↦ neg_pos.mpr (Real.log_neg (div_pos (mul_pos hπ hm.1) two_pos)
      ((div_lt_one two_pos).mpr (by have := (lt_div_iff₀ hπ).mp hm.2; linarith)))
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := fun x ↦ 2 / √Real.pi * Real.exp (-x ^ 2))
    (xInv := fun m ↦ √(-Real.log (√Real.pi * m / 2)))
    (fun x _ ↦ TauCeti.Real.hasDerivAt_erf x)
    (fun x hx ↦ ⟨mul_pos (by positivity) (Real.exp_pos _), by
      simpa using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr (sq_pos_of_ne_zero (Set.mem_Ioi.mp hx).ne'))) (by positivity)⟩)
    (fun _ hm ↦ Real.sqrt_pos.mpr (hpos_log hm))
    (fun x hx ↦ by
      rw [show √Real.pi * (2 / √Real.pi * Real.exp (-x ^ 2)) / 2 = Real.exp (-x ^ 2) by
        field_simp [hπ.ne'], Real.log_exp, neg_neg, Real.sqrt_sq (Set.mem_Ioi.mp hx).le])
    (fun _ hm ↦ by
      rw [Real.sq_sqrt (hpos_log hm).le, neg_neg, Real.exp_log (div_pos (mul_pos hπ hm.1) two_pos)]
      field_simp [hπ.ne']) (fun _ _ ↦ rfl)
/-- Entry V.1 (negative branch): `TauCeti.Real.erf` on `(-∞, 0)` with slope domain `(0, 2 / √π)`. -/
theorem isLegendrePairOn_erf_Iio :
    IsLegendrePairOn TauCeti.Real.erf
      (fun m ↦ -m * √(-Real.log (√Real.pi * m / 2)) -
        TauCeti.Real.erf (-√(-Real.log (√Real.pi * m / 2))))
      (Set.Iio 0) (Set.Ioo 0 (2 / √Real.pi)) := by
  have h := isLegendrePairOn_erf_Ioi.neg_comp_neg; rw [preimage_neg_Ioi, neg_zero] at h
  exact (h.congr_dual fun m _ ↦ by simp only [TauCeti.Real.erf_neg]; ring).congr_primal
    isOpen_Iio fun x _ ↦ by simp only [TauCeti.Real.erf_neg, neg_neg]

/-- Improper-integral representation `erfc x = (2 / √π) * ∫ t in Ioi x, exp (-t ^ 2)`. -/
theorem erfc_eq_integral_Ioi (x : ℝ) :
    TauCeti.Real.erfc x = (2 / √Real.pi) * ∫ t in Set.Ioi x, Real.exp (-t ^ 2) := by
  have hint : Integrable fun t : ℝ ↦ Real.exp (-t ^ 2) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hgauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = √Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hsum : (∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) + ∫ t in Set.Ioi x, Real.exp (-t ^ 2) =
      √Real.pi / 2 :=
    tendsto_nhds_unique (((tendsto_const_nhds (x := ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)).add
      (intervalIntegral_tendsto_integral_Ioi x hint.integrableOn tendsto_id))).congr fun R ↦
        intervalIntegral.integral_add_adjacent_intervals hint.intervalIntegrable
          hint.intervalIntegrable)
      (by simpa [hgauss] using intervalIntegral_tendsto_integral_Ioi 0 hint.integrableOn tendsto_id)
  rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
  have hmul := congrArg (fun z : ℝ ↦ (2 / √Real.pi) * z) hsum
  rw [mul_add, show (2 / √Real.pi) * (√Real.pi / 2) = 1 by field_simp] at hmul; linarith
/-- Entry V.2 (negative branch): `erfc` on `(-∞, 0)` with slope domain `(-2 / √π, 0)`. -/
theorem isLegendrePairOn_erfc_Iio :
    IsLegendrePairOn TauCeti.Real.erfc
      (fun m ↦ -m * √(-Real.log (-√Real.pi * m / 2)) -
        TauCeti.Real.erfc (-√(-Real.log (-√Real.pi * m / 2))))
      (Set.Iio 0) (Set.Ioo (-2 / √Real.pi) 0) := by
  have h := isLegendrePairOn_erf_Iio.const_sub 1; rw [preimage_neg_Ioo, neg_zero, ← neg_div] at h
  exact (h.congr_dual fun m _ ↦ by
    simp only [TauCeti.Real.erfc_def, show √Real.pi * -m / 2 = -√Real.pi * m / 2 by ring]; ring
    ).congr_primal isOpen_Iio fun x _ ↦ (TauCeti.Real.erfc_def x).symm
/-- Entry V.2 (positive branch): `erfc` on `(0, ∞)` with slope domain `(-2 / √π, 0)`. -/
theorem isLegendrePairOn_erfc_Ioi :
    IsLegendrePairOn TauCeti.Real.erfc
      (fun m ↦ m * √(-Real.log (-√Real.pi * m / 2)) -
        TauCeti.Real.erfc (√(-Real.log (-√Real.pi * m / 2))))
      (Set.Ioi 0) (Set.Ioo (-2 / √Real.pi) 0) := by
  have h := isLegendrePairOn_erf_Ioi.const_sub 1; rw [preimage_neg_Ioo, neg_zero, ← neg_div] at h
  exact (h.congr_dual fun m _ ↦ by
    simp only [TauCeti.Real.erfc_def, show √Real.pi * -m / 2 = -√Real.pi * m / 2 by ring]; ring
    ).congr_primal isOpen_Ioi fun x _ ↦ (TauCeti.Real.erfc_def x).symm

/-- Entry V.3 (positive branch): `Real.erfInv` on `(0, 1)` with slope domain `(√π / 2, ∞)`. -/
theorem isLegendrePairOn_erfInv_Ioo_pos :
    IsLegendrePairOn Real.erfInv
      (fun m ↦ -√(Real.log (2 * m / √Real.pi)) +
        m * TauCeti.Real.erf (√(Real.log (2 * m / √Real.pi))))
      (Set.Ioo 0 1) (Set.Ioi (√Real.pi / 2)) := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpos_log : ∀ {m : ℝ}, m ∈ Set.Ioi (√Real.pi / 2) → 0 < Real.log (2 * m / √Real.pi) :=
    fun hm ↦ Real.log_pos ((one_lt_div hπ).mpr (by linarith [Set.mem_Ioi.mp hm]))
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ √Real.pi / 2 * Real.exp (Real.erfInv x ^ 2))
    (xInv := fun m ↦ TauCeti.Real.erf (√(Real.log (2 * m / √Real.pi))))
    (fun _ hx ↦ Real.hasDerivAt_erfInv ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx ↦ by
      simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr
        (sq_pos_of_ne_zero (Real.erfInv_pos_iff.mpr hx).ne')) (by positivity : 0 < √Real.pi / 2))
    (fun _ hm ↦ ⟨TauCeti.Real.erf_zero ▸ TauCeti.Real.strictMono_erf
      (Real.sqrt_pos.mpr (hpos_log hm)), TauCeti.Real.erf_lt_one _⟩)
    (fun x hx ↦ by
      rw [show 2 * (√Real.pi / 2 * Real.exp (Real.erfInv x ^ 2)) / √Real.pi =
          Real.exp (Real.erfInv x ^ 2) by field_simp [hπ.ne'], Real.log_exp,
        Real.sqrt_sq (Real.erfInv_pos_iff.mpr hx).le, Real.erf_erfInv ⟨by linarith [hx.1], hx.2⟩])
    (fun _ hm ↦ by
      rw [Real.erfInv_erf, Real.sq_sqrt (hpos_log hm).le,
        Real.exp_log (div_pos (mul_pos two_pos ((by positivity : 0 < √Real.pi / 2).trans hm)) hπ)]
      field_simp [hπ.ne']) (fun _ _ ↦ by rw [Real.erfInv_erf]; ring)
/-- Entry V.3 (negative branch): `Real.erfInv` on `(-1, 0)` with slope domain `(√π / 2, ∞)`. -/
theorem isLegendrePairOn_erfInv_Ioo_neg :
    IsLegendrePairOn Real.erfInv
      (fun m ↦ √(Real.log (2 * m / √Real.pi)) +
        m * TauCeti.Real.erf (-√(Real.log (2 * m / √Real.pi))))
      (Set.Ioo (-1) 0) (Set.Ioi (√Real.pi / 2)) := by
  have h := isLegendrePairOn_erfInv_Ioo_pos.neg_comp_neg; rw [preimage_neg_Ioo, neg_zero] at h
  exact (h.congr_dual fun m _ ↦ by simp only [TauCeti.Real.erf_neg]; ring).congr_primal
    isOpen_Ioo fun x _ ↦ by simp only [Real.erfInv_neg, neg_neg]
/-- Inverse complementary error function `erfc⁻¹(x) = erf⁻¹(1 - x)` on `(0, 2)`. -/
def erfcInv (x : ℝ) : ℝ := Real.erfInv (1 - x)
theorem erfcInv_def (x : ℝ) : erfcInv x = Real.erfInv (1 - x) := by rfl
@[simp, grind =] theorem erfcInv_apply (x : ℝ) : erfcInv x = Real.erfInv (1 - x) := by rfl
/-- Right-inverse identity `erfc (erfcInv x) = x` for `x ∈ (0, 2)`. -/
theorem erfc_erfcInv {x : ℝ} (hx : x ∈ Set.Ioo 0 2) : TauCeti.Real.erfc (erfcInv x) = x := by
  rw [erfcInv_apply, TauCeti.Real.erfc_def,
    Real.erf_erfInv ⟨by linarith [hx.2], by linarith [hx.1]⟩]; ring
/-- Left-inverse identity `erfcInv (erfc y) = y` for all `y : ℝ`. -/
theorem erfcInv_erfc (y : ℝ) : erfcInv (TauCeti.Real.erfc y) = y := by
  rw [erfcInv_apply, TauCeti.Real.erfc_def, sub_sub_cancel, Real.erfInv_erf]
/-- Entry V.4 (left branch): `erfcInv` on `(0, 1)` with slope domain `(-∞, -√π / 2)`. -/
theorem isLegendrePairOn_erfcInv_Ioo_left :
    IsLegendrePairOn erfcInv
      (fun m ↦ -√(Real.log (-2 * m / √Real.pi)) +
        m * TauCeti.Real.erfc (√(Real.log (-2 * m / √Real.pi))))
      (Set.Ioo 0 1) (Set.Iio (-√Real.pi / 2)) := by
  have h := isLegendrePairOn_erfInv_Ioo_pos.comp_const_sub 1
  rw [preimage_one_sub_Ioo, sub_self, sub_zero, preimage_neg_Ioi, ← neg_div] at h
  exact h.congr_dual fun m _ ↦ by
    simp only [TauCeti.Real.erfc_def, show 2 * -m / √Real.pi = -2 * m / √Real.pi by ring]; ring
/-- Entry V.4 (right branch): `erfcInv` on `(1, 2)` with slope domain `(-∞, -√π / 2)`. -/
theorem isLegendrePairOn_erfcInv_Ioo_right :
    IsLegendrePairOn erfcInv
      (fun m ↦ √(Real.log (-2 * m / √Real.pi)) +
        m * TauCeti.Real.erfc (-√(Real.log (-2 * m / √Real.pi))))
      (Set.Ioo 1 2) (Set.Iio (-√Real.pi / 2)) := by
  have h := isLegendrePairOn_erfInv_Ioo_neg.comp_const_sub 1
  rw [preimage_one_sub_Ioo, sub_zero, sub_neg_eq_add, one_add_one_eq_two,
    preimage_neg_Ioi, ← neg_div] at h
  exact h.congr_dual fun m _ ↦ by
    simp only [TauCeti.Real.erfc_def, show 2 * -m / √Real.pi = -2 * m / √Real.pi by ring]; ring
/-! ### Entries V.5–V.10: Gaussian, Q-Function, Probit, Cauchy, and Student's `t` -/
/-- Standard normal cumulative distribution function `Φ(x) = (2π)⁻¹/² ∫_{-∞}^x exp (-t² / 2) dt`. -/
def standardNormalCDF (x : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * ∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2)
theorem standardNormalCDF_def (x : ℝ) :
    standardNormalCDF x = (√(2 * Real.pi))⁻¹ * ∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2) := by rfl
@[simp, grind =] theorem standardNormalCDF_apply (x : ℝ) :
    standardNormalCDF x = (√(2 * Real.pi))⁻¹ * ∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2) := by rfl
/-- Relation `Φ(x) = 1 - Q(x)` with the standard Gaussian upper tail function. -/
theorem standardNormalCDF_eq_one_sub_gaussianQ (x : ℝ) :
    standardNormalCDF x = 1 - ProbabilityTheory.gaussianQ x := by
  have hint : Integrable fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) := by
    convert integrable_exp_neg_mul_sq (b := 1 / 2) one_half_pos using 2; ring_nf
  have hsplit := integral_add_compl (s := Set.Iic x) measurableSet_Iic hint
  have huniv : ∫ t : ℝ, Real.exp (-t ^ 2 / 2) = √(2 * Real.pi) := by
    have hg := integral_gaussian (1 / 2)
    rw [show (fun t : ℝ ↦ Real.exp (-(1 / 2) * t ^ 2)) = fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) from
      funext fun t ↦ by ring_nf, show Real.pi / (1 / 2) = 2 * Real.pi by ring] at hg; exact hg
  rw [Set.compl_Iic, huniv] at hsplit; rw [standardNormalCDF_apply]
  have hmul := congrArg (fun z : ℝ ↦ (√(2 * Real.pi))⁻¹ * z) hsplit
  rw [mul_add, inv_mul_cancel₀ (by positivity)] at hmul
  rw [ProbabilityTheory.gaussianQ_def]; linarith
/-- Identification of `standardNormalCDF` with `ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
theorem standardNormalCDF_eq_cdf (x : ℝ) :
    standardNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
  rw [standardNormalCDF_eq_one_sub_gaussianQ, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]; ring
private lemma standardNormalCDF_eq_half_add_erf (x : ℝ) :
    standardNormalCDF x = (1 / 2) * TauCeti.Real.erf (x / √2) + 1 / 2 := by
  rw [standardNormalCDF_eq_one_sub_gaussianQ, ProbabilityTheory.gaussianQ_eq_erfc_div_two,
    TauCeti.Real.erfc_def]; ring
private lemma standardNormalCDF_neg (x : ℝ) : standardNormalCDF (-x) = 1 - standardNormalCDF x := by
  rw [standardNormalCDF_eq_one_sub_gaussianQ, standardNormalCDF_eq_one_sub_gaussianQ,
    ProbabilityTheory.gaussianQ_neg]
private lemma hasDerivAt_standardNormalCDF (x : ℝ) :
    HasDerivAt standardNormalCDF ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) x := by
  refine (((ProbabilityTheory.hasDerivAt_gaussianQ x).const_sub (1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall standardNormalCDF_eq_one_sub_gaussianQ)).congr_deriv ?_
  rw [neg_neg, TauCeti.Probability.gaussianPDFReal_zero_one]; ring_nf
private lemma neg_log_two_pi_mul_sq_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1 / √(2 * Real.pi)) :
    0 < -Real.log (2 * Real.pi * m ^ 2) := by
  have hc : 0 < √(2 * Real.pi) := by positivity
  have hm_lt : m * √(2 * Real.pi) < 1 := by rwa [lt_div_iff₀ hc] at hm1
  have hsq : 2 * Real.pi * m ^ 2 < 1 := by
    have h1 : 2 * Real.pi * m ^ 2 = (m * √(2 * Real.pi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [mul_pos hm0 hc]
  exact neg_pos.mpr (Real.log_neg (by positivity) hsq)
/-- Entry V.5 (positive branch): `Φ` on `(0, ∞)` with slope domain `(0, 1 / √(2π))`. -/
theorem isLegendrePairOn_standardNormalCDF_Ioi :
    IsLegendrePairOn standardNormalCDF
      (fun m ↦ m * √(-Real.log (2 * Real.pi * m ^ 2)) -
        standardNormalCDF (√(-Real.log (2 * Real.pi * m ^ 2))))
      (Set.Ioi 0) (Set.Ioo 0 (1 / √(2 * Real.pi))) := by
  have hc : 0 < √(2 * Real.pi) := by positivity
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
    (xInv := fun m ↦ √(-Real.log (2 * Real.pi * m ^ 2)))
    (fun x _ ↦ hasDerivAt_standardNormalCDF x)
    (fun x hx ↦ ⟨mul_pos (by positivity) (Real.exp_pos _), by
      rw [one_div]; simpa using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr
        (by nlinarith [sq_pos_of_ne_zero (Set.mem_Ioi.mp hx).ne'])) (by positivity)⟩)
    (fun _ hm ↦ Real.sqrt_pos.mpr (neg_log_two_pi_mul_sq_pos hm.1 hm.2))
    (fun x hx ↦ by
      rw [show 2 * Real.pi * ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) ^ 2 =
          Real.exp (-x ^ 2) by
        rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        field_simp [(by positivity : (2 * Real.pi) ≠ 0)]; ring_nf,
        Real.log_exp, neg_neg, Real.sqrt_sq (Set.mem_Ioi.mp hx).le])
    (fun m hm ↦ by
      rw [Real.sq_sqrt (neg_log_two_pi_mul_sq_pos hm.1 hm.2).le,
        show -(-Real.log (2 * Real.pi * m ^ 2)) / 2 = Real.log (2 * Real.pi * m ^ 2) / 2 by ring,
        Real.exp_half, Real.exp_log (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos hm.1)),
        Real.sqrt_mul (mul_pos two_pos Real.pi_pos).le (m ^ 2), Real.sqrt_sq hm.1.le]
      field_simp [hc.ne']) (fun _ _ ↦ rfl)
/-- Entry V.5 (negative branch): `Φ` on `(-∞, 0)` with slope domain `(0, 1 / √(2π))`. -/
theorem isLegendrePairOn_standardNormalCDF_Iio :
    IsLegendrePairOn standardNormalCDF
      (fun m ↦ -m * √(-Real.log (2 * Real.pi * m ^ 2)) -
        standardNormalCDF (-√(-Real.log (2 * Real.pi * m ^ 2))))
      (Set.Iio 0) (Set.Ioo 0 (1 / √(2 * Real.pi))) := by
  have h := isLegendrePairOn_standardNormalCDF_Ioi.one_sub_comp_neg
  rw [preimage_neg_Ioi, neg_zero] at h
  exact (h.congr_dual fun m _ ↦ by simp only [standardNormalCDF_neg]; ring).congr_primal
    isOpen_Iio fun x _ ↦ by simp only [standardNormalCDF_neg]; ring
/-- Entry V.6 (negative branch): `gaussianQ` on `(-∞, 0)` with slope domain `(-1 / √(2π), 0)`. -/
theorem isLegendrePairOn_gaussianQ_Iio :
    IsLegendrePairOn ProbabilityTheory.gaussianQ
      (fun m ↦ -m * √(-Real.log (2 * Real.pi * m ^ 2)) - 1 +
        standardNormalCDF (-√(-Real.log (2 * Real.pi * m ^ 2))))
      (Set.Iio 0) (Set.Ioo (-1 / √(2 * Real.pi)) 0) := by
  have h := isLegendrePairOn_standardNormalCDF_Iio.const_sub 1
  rw [preimage_neg_Ioo, neg_zero, ← neg_div] at h
  exact (h.congr_dual fun m _ ↦ by simp only [neg_sq]; ring).congr_primal isOpen_Iio
    fun x _ ↦ by simp only [standardNormalCDF_eq_one_sub_gaussianQ]; ring
/-- Entry V.6 (positive branch): `gaussianQ` on `(0, ∞)` with slope domain `(-1 / √(2π), 0)`. -/
theorem isLegendrePairOn_gaussianQ_Ioi :
    IsLegendrePairOn ProbabilityTheory.gaussianQ
      (fun m ↦ m * √(-Real.log (2 * Real.pi * m ^ 2)) - 1 +
        standardNormalCDF (√(-Real.log (2 * Real.pi * m ^ 2))))
      (Set.Ioi 0) (Set.Ioo (-1 / √(2 * Real.pi)) 0) := by
  have h := isLegendrePairOn_standardNormalCDF_Ioi.const_sub 1
  rw [preimage_neg_Ioo, neg_zero, ← neg_div] at h
  exact (h.congr_dual fun m _ ↦ by simp only [neg_sq]; ring).congr_primal isOpen_Ioi
    fun x _ ↦ by simp only [standardNormalCDF_eq_one_sub_gaussianQ]; ring
/-- Standard normal quantile (probit) function `Φ⁻¹(x) = √2 * erf⁻¹(2 * x - 1)`. -/
def standardNormalQuantile (x : ℝ) : ℝ := √2 * Real.erfInv (2 * x - 1)
theorem standardNormalQuantile_def (x : ℝ) :
    standardNormalQuantile x = √2 * Real.erfInv (2 * x - 1) := by rfl
@[simp, grind =] theorem standardNormalQuantile_apply (x : ℝ) :
    standardNormalQuantile x = √2 * Real.erfInv (2 * x - 1) := by rfl
/-- Right-inverse identity `Φ(Φ⁻¹(x)) = x` for `x ∈ (0, 1)`. -/
theorem standardNormalCDF_standardNormalQuantile {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    standardNormalCDF (standardNormalQuantile x) = x := by
  rw [standardNormalQuantile_apply, standardNormalCDF_eq_half_add_erf,
    mul_div_cancel_left₀ _ (by positivity),
    Real.erf_erfInv ⟨by linarith [hx.1], by linarith [hx.2]⟩]; ring
/-- Left-inverse identity `Φ⁻¹(Φ(y)) = y` for all `y : ℝ`. -/
theorem standardNormalQuantile_standardNormalCDF (y : ℝ) :
    standardNormalQuantile (standardNormalCDF y) = y := by
  rw [standardNormalQuantile_apply, standardNormalCDF_eq_half_add_erf,
    show 2 * ((1 / 2) * TauCeti.Real.erf (y / √2) + 1 / 2) - 1 = TauCeti.Real.erf (y / √2) by ring,
    Real.erfInv_erf, mul_div_cancel₀ _ (by positivity)]
private lemma hasDerivAt_standardNormalQuantile {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt standardNormalQuantile
      (√(2 * Real.pi) * Real.exp (standardNormalQuantile x ^ 2 / 2)) x := by
  refine (((Real.hasDerivAt_erfInv ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp x
    (((hasDerivAt_id' x).const_mul (2 : ℝ)).sub_const (1 : ℝ))).const_mul √2).congr_deriv ?_
  rw [standardNormalQuantile_apply, mul_pow, Real.sq_sqrt zero_le_two,
    show 2 * Real.erfInv (2 * x - 1) ^ 2 / 2 = Real.erfInv (2 * x - 1) ^ 2 by ring,
    Real.sqrt_mul zero_le_two]; ring
private lemma log_probit_arg_pos {m : ℝ} (hm : √(2 * Real.pi) < m) :
    0 < Real.log (m ^ 2 / (2 * Real.pi)) := by
  have h1 : 2 * Real.pi = √(2 * Real.pi) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  exact Real.log_pos
    ((one_lt_div (by positivity)).mpr (by nlinarith [Real.sqrt_nonneg (2 * Real.pi)]))
/-- Entry V.7 (right branch): `standardNormalQuantile` on `(1 / 2, 1)`, slopes `(√(2π), ∞)`. -/
theorem isLegendrePairOn_standardNormalQuantile_Ioo_right :
    IsLegendrePairOn standardNormalQuantile
      (fun m ↦ -√(Real.log (m ^ 2 / (2 * Real.pi))) +
        m * standardNormalCDF (√(Real.log (m ^ 2 / (2 * Real.pi)))))
      (Set.Ioo (1 / 2) 1) (Set.Ioi (√(2 * Real.pi))) := by
  have hc : 0 < √(2 * Real.pi) := by positivity
  have hpos_of_gt : ∀ {x : ℝ}, x ∈ Set.Ioo (1 / 2) 1 → 0 < standardNormalQuantile x := fun hx ↦
    mul_pos (Real.sqrt_pos.mpr two_pos)
      (Real.erfInv_pos_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ √(2 * Real.pi) * Real.exp (standardNormalQuantile x ^ 2 / 2))
    (xInv := fun m ↦ standardNormalCDF (√(Real.log (m ^ 2 / (2 * Real.pi)))))
    (fun _ hx ↦ hasDerivAt_standardNormalQuantile ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx ↦ by
      simpa using mul_lt_mul_of_pos_left
        (Real.one_lt_exp_iff.mpr (div_pos (sq_pos_of_pos (hpos_of_gt hx)) two_pos)) hc)
    (fun m hm ↦ by
      change standardNormalCDF (√(Real.log (m ^ 2 / (2 * Real.pi)))) ∈ Set.Ioo (1 / 2) 1
      rw [standardNormalCDF_eq_half_add_erf]
      set u := √(Real.log (m ^ 2 / (2 * Real.pi))) / √2
      have hu : 0 < u := div_pos (Real.sqrt_pos.mpr (log_probit_arg_pos hm)) (by positivity)
      exact ⟨by linarith [TauCeti.Real.erf_pos hu], by linarith [TauCeti.Real.erf_lt_one u]⟩)
    (fun x hx ↦ by
      rw [show (√(2 * Real.pi) * Real.exp (standardNormalQuantile x ^ 2 / 2)) ^ 2 /
            (2 * Real.pi) = Real.exp (standardNormalQuantile x ^ 2) by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
          field_simp [(by positivity : (2 * Real.pi) ≠ 0)]; ring_nf,
        Real.log_exp, Real.sqrt_sq (hpos_of_gt hx).le,
        standardNormalCDF_standardNormalQuantile ⟨by linarith [hx.1], hx.2⟩])
    (fun m hm ↦ by
      rw [standardNormalQuantile_standardNormalCDF, Real.sq_sqrt (log_probit_arg_pos hm).le,
        Real.exp_half, Real.exp_log (div_pos (sq_pos_of_pos (hc.trans hm)) (by positivity)),
        Real.sqrt_div (sq_nonneg m), Real.sqrt_sq (hc.trans hm).le]
      field_simp [hc.ne']) (fun _ _ ↦ by rw [standardNormalQuantile_standardNormalCDF]; ring)
/-- Entry V.7 (left branch): `standardNormalQuantile` on `(0, 1 / 2)`, slopes `(√(2π), ∞)`. -/
theorem isLegendrePairOn_standardNormalQuantile_Ioo_left :
    IsLegendrePairOn standardNormalQuantile
      (fun m ↦ √(Real.log (m ^ 2 / (2 * Real.pi))) +
        m * standardNormalCDF (-√(Real.log (m ^ 2 / (2 * Real.pi)))))
      (Set.Ioo 0 (1 / 2)) (Set.Ioi (√(2 * Real.pi))) := by
  have h := (isLegendrePairOn_standardNormalQuantile_Ioo_right.comp_const_sub 1).const_sub 0
  rw [preimage_one_sub_Ioo, sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    preimage_neg_Ioi, preimage_neg_Iio, neg_neg] at h
  exact (h.congr_dual fun m _ ↦ by simp only [standardNormalCDF_neg, neg_neg]; ring).congr_primal
    isOpen_Ioo fun x _ ↦ by
      simp only [standardNormalQuantile_apply, show 2 * (1 - x) - 1 = -(2 * x - 1) by ring,
        Real.erfInv_neg]; ring
/-- Standard Cauchy cumulative distribution function `π⁻¹ ∫_{-∞}^x (1 + t²)⁻¹ dt`. -/
def cauchyCDF (x : ℝ) : ℝ := Real.pi⁻¹ * ∫ t in Set.Iic x, (1 + t ^ 2)⁻¹
theorem cauchyCDF_def (x : ℝ) : cauchyCDF x = Real.pi⁻¹ * ∫ t in Set.Iic x, (1 + t ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem cauchyCDF_apply (x : ℝ) :
    cauchyCDF x = Real.pi⁻¹ * ∫ t in Set.Iic x, (1 + t ^ 2)⁻¹ := by rfl
/-- Closed-form arctangent evaluation `cauchyCDF x = 1 / 2 + π⁻¹ * arctan x`. -/
theorem cauchyCDF_eq_half_add_inv_pi_mul_arctan (x : ℝ) :
    cauchyCDF x = 1 / 2 + Real.pi⁻¹ * Real.arctan x := by
  have hcont : Continuous fun t : ℝ ↦ (1 + t ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2).inv₀ fun t ↦ by positivity
  have hint : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Set.Iic x) := by
    convert integrableOn_rpow_quad_Iic zero_lt_one x using 2 with t
    rw [div_one, show -(1 + 1 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hlim2 : Tendsto (fun R : ℝ ↦ Real.arctan x - Real.arctan R) atBot
      (𝓝 (Real.pi / 2 + Real.arctan x)) := by
    convert (tendsto_const_nhds (x := Real.arctan x)).sub
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds) using 2; ring
  have heq : ∫ t in Set.Iic x, (1 + t ^ 2)⁻¹ = Real.pi / 2 + Real.arctan x :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Iic x hint tendsto_id)
      (hlim2.congr fun R ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (Real.hasDerivAt_arctan t).congr_deriv (one_div _))
        (hcont.intervalIntegrable R x)).symm)
  rw [cauchyCDF_apply, heq, mul_add]; congr 1; field_simp [Real.pi_pos.ne']
private lemma hasDerivAt_cauchyCDF (x : ℝ) : HasDerivAt cauchyCDF (Real.pi⁻¹ * (1 + x ^ 2)⁻¹) x :=
  (((Real.hasDerivAt_arctan x).const_mul Real.pi⁻¹).const_add (1 / 2)).congr_of_eventuallyEq
    (Eventually.of_forall cauchyCDF_eq_half_add_inv_pi_mul_arctan) |>.congr_deriv (by simp)
/-- Entry V.8 (positive branch): `cauchyCDF` on `(0, ∞)` with slope domain `(0, 1 / π)`. -/
theorem isLegendrePairOn_cauchyCDF_Ioi :
    IsLegendrePairOn cauchyCDF
      (fun m ↦ m * √((1 - Real.pi * m) / (Real.pi * m)) -
        Real.pi⁻¹ * Real.arctan (√((1 - Real.pi * m) / (Real.pi * m))) - 1 / 2)
      (Set.Ioi 0) (Set.Ioo 0 (1 / Real.pi)) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := fun x ↦ Real.pi⁻¹ * (1 + x ^ 2)⁻¹)
    (xInv := fun m ↦ √((1 - Real.pi * m) / (Real.pi * m)))
    (fun x _ ↦ hasDerivAt_cauchyCDF x)
    (fun x hx ↦ ⟨by positivity, by
      rw [one_div]; exact mul_lt_of_lt_one_right (inv_pos.mpr hπ)
        (inv_lt_one_of_one_lt₀ (by nlinarith [sq_pos_of_ne_zero (Set.mem_Ioi.mp hx).ne']))⟩)
    (fun _ hm ↦ Real.sqrt_pos.mpr
      (div_pos (sub_pos.mpr (by linarith [(lt_div_iff₀ hπ).mp hm.2])) (mul_pos hπ hm.1)))
    (fun x hx ↦ by
      rw [show (1 - Real.pi * (Real.pi⁻¹ * (1 + x ^ 2)⁻¹)) /
          (Real.pi * (Real.pi⁻¹ * (1 + x ^ 2)⁻¹)) = x ^ 2 by field_simp [hπ.ne']; ring,
        Real.sqrt_sq (Set.mem_Ioi.mp hx).le])
    (fun m hm ↦ by
      rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (by linarith [(lt_div_iff₀ hπ).mp hm.2]))
        (mul_pos hπ hm.1).le)]; field_simp [hπ.ne', hm.1.ne']; ring)
    (fun m _ ↦ by rw [cauchyCDF_eq_half_add_inv_pi_mul_arctan]; ring)
/-- Entry V.8 (negative branch): `cauchyCDF` on `(-∞, 0)` with slope domain `(0, 1 / π)`. -/
theorem isLegendrePairOn_cauchyCDF_Iio :
    IsLegendrePairOn cauchyCDF
      (fun m ↦ -m * √((1 - Real.pi * m) / (Real.pi * m)) +
        Real.pi⁻¹ * Real.arctan (√((1 - Real.pi * m) / (Real.pi * m))) - 1 / 2)
      (Set.Iio 0) (Set.Ioo 0 (1 / Real.pi)) := by
  have h := isLegendrePairOn_cauchyCDF_Ioi.one_sub_comp_neg; rw [preimage_neg_Ioi, neg_zero] at h
  exact (h.congr_dual fun m _ ↦ by ring).congr_primal isOpen_Iio fun x _ ↦ by
    simp only [cauchyCDF_eq_half_add_inv_pi_mul_arctan, Real.arctan_neg]; ring
/-- Student's `t` cumulative distribution function with `2` degrees of freedom. -/
def studentT2CDF (x : ℝ) : ℝ := (√2 / 4) * ∫ t in Set.Iic x, (1 + t ^ 2 / 2) ^ (-(3 : ℝ) / 2)
theorem studentT2CDF_def (x : ℝ) :
    studentT2CDF x = (√2 / 4) * ∫ t in Set.Iic x, (1 + t ^ 2 / 2) ^ (-(3 : ℝ) / 2) := by rfl
@[simp, grind =] theorem studentT2CDF_apply (x : ℝ) :
    studentT2CDF x = (√2 / 4) * ∫ t in Set.Iic x, (1 + t ^ 2 / 2) ^ (-(3 : ℝ) / 2) := by rfl
private lemma hasDerivAt_studentT2_antideriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / 2 + (√2 * t / 4) * (1 + t ^ 2 / 2) ^ (-(1 : ℝ) / 2))
      ((√2 / 4) * (1 + x ^ 2 / 2) ^ (-(3 : ℝ) / 2)) x := by
  have hb : 0 < 1 + x ^ 2 / 2 := by positivity
  have hd_base : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / 2) x x := by
    simpa using (((hasDerivAt_pow 2 x).div_const (2 : ℝ)).const_add (1 : ℝ)).congr_deriv (by ring)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ √2 * t / 4) (√2 / 4) x := by
    simpa using ((hasDerivAt_id' x).const_mul √2 |>.div_const (4 : ℝ))
  refine ((hd_lin.mul (hd_base.rpow_const (p := -(1 : ℝ) / 2) (Or.inl hb.ne'))).const_add
    (1 / 2)).congr_deriv ?_
  rw [show (1 + x ^ 2 / 2) ^ (-(1 : ℝ) / 2 - 1) = (1 + x ^ 2 / 2) ^ (-(3 : ℝ) / 2) by congr 1; ring,
    show -(1 : ℝ) / 2 = 1 + -(3 : ℝ) / 2 by ring, Real.rpow_one_add' hb.le (by norm_num)]; ring
/-- Closed-form algebraic evaluation of `studentT2CDF` (correcting the `/ 2` omission in
`arXiv:2208.05043v1` Entry V.9). -/
theorem studentT2CDF_eq_closed_form (x : ℝ) :
    studentT2CDF x = 1 / 2 + (√2 * x / 4) * (1 + x ^ 2 / 2) ^ (-(1 : ℝ) / 2) := by
  have hint :
      IntegrableOn (fun t : ℝ ↦ (√2 / 4) * (1 + t ^ 2 / 2) ^ (-(3 : ℝ) / 2)) (Set.Iic x) := by
    have h := (integrableOn_rpow_quad_Iic (by norm_num : (0 : ℝ) < 2) x).const_mul (√2 / 4)
    rwa [show -(2 + 1 : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num] at h
  let H : ℝ → ℝ := fun t ↦ 1 / 2 + (√2 * t / 4) * (1 + t ^ 2 / 2) ^ (-(1 : ℝ) / 2)
  have hlimH : Tendsto H atBot (𝓝 0) := by
    have hsq_top : Tendsto (fun t : ℝ ↦ t ^ 2) atBot atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr neg_sq
    have hsub : Tendsto (fun t : ℝ ↦ (1 + 2 / t ^ 2) ^ (-(1 : ℝ) / 2)) atBot (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ 1 + 2 / t ^ 2) atBot (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq_top)
      simpa [Function.comp_def] using (Real.continuousAt_rpow_const (x := 1) (q := -(1 : ℝ) / 2)
        (Or.inl one_ne_zero)).tendsto.comp h0
    have hH' : Tendsto (fun t : ℝ ↦ 1 / 2 + -(1 / 2 : ℝ) * (1 + 2 / t ^ 2) ^ (-(1 : ℝ) / 2))
        atBot (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hsub.const_mul (-(1 / 2 : ℝ)))
    refine hH'.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t (ht : t < 0)
    dsimp [H]; have ht_pos : 0 < -t := neg_pos.mpr ht
    rw [show 1 + t ^ 2 / 2 = ((-t) / √2) ^ 2 * (1 + 2 / t ^ 2) by
        rw [div_pow, Real.sq_sqrt zero_le_two, neg_sq]; field_simp [ht.ne]; ring,
      Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast ((-t) / √2) 2,
      ← Real.rpow_mul (by positivity)]; push_cast
    rw [show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by ring, Real.rpow_neg_one, inv_div]
    field_simp [ht.ne, (by positivity : √2 ≠ 0)]; rw [Real.sq_sqrt zero_le_two]; ring
  have hcont_int : Continuous fun t : ℝ ↦ (√2 / 4) * (1 + t ^ 2 / 2) ^ (-(3 : ℝ) / 2) :=
    continuous_const.mul ((by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2 / 2).rpow_const
      fun t ↦ Or.inl (by positivity : 1 + t ^ 2 / 2 ≠ 0))
  rw [studentT2CDF_apply, ← integral_const_mul]
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Iic x hint tendsto_id)
    ((by simpa using (tendsto_const_nhds (x := H x)).sub hlimH :
        Tendsto (fun R : ℝ ↦ H x - H R) atBot (𝓝 (H x))).congr fun R ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_studentT2_antideriv t) (hcont_int.intervalIntegrable R x)).symm)
/-- Counterexample showing `arXiv:2208.05043v1` Entry V.9 fails at `x = 1` (missing `/ 2`). -/
theorem studentT2CDF_one_ne_source_erratum :
    studentT2CDF 1 ≠ 1 / 2 + (√2 * 1 / 4) * (1 + (1 : ℝ) ^ 2) ^ (-(1 : ℝ) / 2) := by
  rw [studentT2CDF_eq_closed_form]; intro h
  have h2 : ((3 : ℝ) / 2) ^ (-(1 : ℝ) / 2) = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hmul : (√2 * 1 / 4) * (1 + (1 : ℝ) ^ 2 / 2) ^ (-(1 : ℝ) / 2) =
        (√2 * 1 / 4) * (1 + (1 : ℝ) ^ 2) ^ (-(1 : ℝ) / 2) := by linarith
    have h3 := mul_left_cancel₀ (by positivity : √2 * 1 / 4 ≠ 0) hmul; norm_num at h3 ⊢; exact h3
  have h3 := congrArg (fun z : ℝ ↦ z ^ (-2 : ℝ)) h2
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h3; norm_num at h3
/-- Real Euler beta function `B(x, y) = Re(Β(x, y))`. -/
def betaReal (x y : ℝ) : ℝ := (Complex.betaIntegral x y).re
theorem betaReal_def (x y : ℝ) : betaReal x y = (Complex.betaIntegral x y).re := by rfl
@[simp, grind =] theorem betaReal_apply (x y : ℝ) :
    betaReal x y = (Complex.betaIntegral x y).re := by rfl
/-- Gamma-function identity `betaReal x y = Γ(x) Γ(y) / Γ(x + y)` for positive `x, y`. -/
theorem betaReal_eq_gamma_mul_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    betaReal x y = Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
  rw [betaReal_apply, Complex.betaIntegral_eq_Gamma_mul_div x y (by simpa) (by simpa),
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
/-- Positivity of `betaReal x y` for `0 < x` and `0 < y`. -/
theorem betaReal_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < betaReal x y := by
  rw [betaReal_eq_gamma_mul_div hx hy]; positivity
/-- Student's `t` cumulative distribution function with `ν > 0` degrees of freedom. -/
def studentTCDF (ν x : ℝ) : ℝ :=
  (√ν * betaReal (1 / 2) (ν / 2))⁻¹ * ∫ t in Set.Iic x, (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2)
theorem studentTCDF_def (ν x : ℝ) :
    studentTCDF ν x = (√ν * betaReal (1 / 2) (ν / 2))⁻¹ *
      ∫ t in Set.Iic x, (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2) := by rfl
@[simp, grind =] theorem studentTCDF_apply (ν x : ℝ) :
    studentTCDF ν x = (√ν * betaReal (1 / 2) (ν / 2))⁻¹ *
      ∫ t in Set.Iic x, (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2) := by rfl
private lemma studentT_radicand_pos {ν m : ℝ} (hν : 0 < ν) (hm0 : 0 < m)
    (hm1 : m < 1 / (√ν * betaReal (1 / 2) (ν / 2))) :
    0 < ν * (1 / (m * (√ν * betaReal (1 / 2) (ν / 2))) ^ ((2 : ℝ) / (ν + 1)) - 1) := by
  have hb : 0 < √ν * betaReal (1 / 2) (ν / 2) :=
    mul_pos (Real.sqrt_pos.mpr hν) (betaReal_pos one_half_pos (half_pos hν))
  have hmb1 : m * (√ν * betaReal (1 / 2) (ν / 2)) < 1 := by rwa [lt_div_iff₀ hb] at hm1
  exact mul_pos hν (sub_pos.mpr ((one_lt_div (Real.rpow_pos_of_pos (mul_pos hm0 hb) _)).mpr
    (Real.rpow_lt_one (mul_nonneg hm0.le hb.le) hmb1 (by positivity))))
private lemma isLegendrePairOn_studentTCDF_signed {ν s : ℝ} (hν : 0 < ν) (hs : s = 1 ∨ s = -1)
    (U : Set ℝ) (hU : ∀ x, x ∈ U ↔ 0 < s * x) :
    IsLegendrePairOn (studentTCDF ν)
      (fun m ↦ s * m *
          √(ν * (1 / (m * (√ν * betaReal (1 / 2) (ν / 2))) ^ ((2 : ℝ) / (ν + 1)) - 1)) -
        studentTCDF ν
          (s * √(ν * (1 / (m * (√ν * betaReal (1 / 2) (ν / 2))) ^ ((2 : ℝ) / (ν + 1)) - 1))))
      U (Set.Ioo 0 (1 / (√ν * betaReal (1 / 2) (ν / 2)))) := by
  set b : ℝ := √ν * betaReal (1 / 2) (ν / 2)
  have hb : 0 < b := mul_pos (Real.sqrt_pos.mpr hν) (betaReal_pos one_half_pos (half_pos hν))
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcont : Continuous fun t : ℝ ↦ (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2 / ν).rpow_const fun t ↦ Or.inl (by positivity)
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ b⁻¹ * (1 + x ^ 2 / ν) ^ (-(ν + 1) / 2))
    (xInv := fun m ↦ s * √(ν * (1 / (m * b) ^ ((2 : ℝ) / (ν + 1)) - 1)))
    (fun x _ ↦
      (hasDerivAt_integral_Iic_continuous hcont (integrableOn_rpow_quad_Iic hν) x).const_mul _)
    (fun x hx ↦ by
      have hgt : 1 < 1 + x ^ 2 / ν := lt_add_of_pos_right 1
        (div_pos (sq_pos_of_ne_zero (right_ne_zero_of_mul ((hU x).mp hx).ne')) hν)
      exact ⟨mul_pos (inv_pos.mpr hb) (Real.rpow_pos_of_pos (by positivity) _), by
        rw [one_div]; simpa using mul_lt_mul_of_pos_left
          (Real.rpow_lt_one_of_one_lt_of_neg hgt (by linarith : -(ν + 1) / 2 < 0))
          (inv_pos.mpr hb)⟩)
    (fun _ hm ↦ (hU _).mpr (by
      rw [← mul_assoc, ← sq, hs2, one_mul]
      exact Real.sqrt_pos.mpr (studentT_radicand_pos hν hm.1 hm.2)))
    (fun x hx ↦ by
      have hsx : 0 < s * x := (hU x).mp hx; have hbase : 0 < 1 + x ^ 2 / ν := by positivity
      rw [show b⁻¹ * (1 + x ^ 2 / ν) ^ (-(ν + 1) / 2) * b = (1 + x ^ 2 / ν) ^ (-(ν + 1) / 2) by
          field_simp [hb.ne'], ← Real.rpow_mul hbase.le,
        show (-(ν + 1) / 2) * ((2 : ℝ) / (ν + 1)) = -1 by field_simp [show ν + 1 ≠ 0 by linarith],
        Real.rpow_neg_one, one_div, inv_inv, add_sub_cancel_left, mul_div_cancel₀ _ hν.ne',
        show x ^ 2 = (s * x) ^ 2 by rw [mul_pow, hs2, one_mul],
        Real.sqrt_sq hsx.le, ← mul_assoc, ← sq, hs2, one_mul])
    (fun m hm ↦ by
      have hrad := studentT_radicand_pos hν hm.1 hm.2; have hmb : 0 < m * b := mul_pos hm.1 hb
      rw [show 1 + (s * √(ν * (1 / (m * b) ^ ((2 : ℝ) / (ν + 1)) - 1))) ^ 2 / ν =
          (m * b) ^ (-((2 : ℝ) / (ν + 1))) by
          rw [mul_pow, hs2, one_mul, Real.sq_sqrt hrad.le, mul_div_cancel_left₀ _ hν.ne',
            add_sub_cancel, one_div, Real.rpow_neg hmb.le], ← Real.rpow_mul hmb.le,
        show -((2 : ℝ) / (ν + 1)) * (-(ν + 1) / 2) = 1 by field_simp [show ν + 1 ≠ 0 by linarith],
        Real.rpow_one]; field_simp [hb.ne']) (fun _ _ ↦ by ring)
/-- Entry V.10 (positive branch): `studentTCDF ν` on `(0, ∞)` with slope domain `(0, 1 / b)`. -/
theorem isLegendrePairOn_studentTCDF_Ioi {ν : ℝ} (hν : 0 < ν) :
    IsLegendrePairOn (studentTCDF ν)
      (fun m ↦ m * √(ν * (1 / (m * (√ν * betaReal (1 / 2) (ν / 2))) ^ ((2 : ℝ) / (ν + 1)) - 1)) -
        studentTCDF ν
          (√(ν * (1 / (m * (√ν * betaReal (1 / 2) (ν / 2))) ^ ((2 : ℝ) / (ν + 1)) - 1))))
      (Set.Ioi 0) (Set.Ioo 0 (1 / (√ν * betaReal (1 / 2) (ν / 2)))) :=
  (isLegendrePairOn_studentTCDF_signed hν (Or.inl rfl) (Set.Ioi 0) fun _ ↦ by simp).congr_dual
    fun _ _ ↦ by simp only [one_mul]
/-- Entry V.10 (negative branch): `studentTCDF ν` on `(-∞, 0)` with slope domain `(0, 1 / b)`. -/
theorem isLegendrePairOn_studentTCDF_Iio {ν : ℝ} (hν : 0 < ν) :
    IsLegendrePairOn (studentTCDF ν)
      (fun m ↦ -m * √(ν * (1 / (m * (√ν * betaReal (1 / 2) (ν / 2))) ^ ((2 : ℝ) / (ν + 1)) - 1)) -
        studentTCDF ν
          (-√(ν * (1 / (m * (√ν * betaReal (1 / 2) (ν / 2))) ^ ((2 : ℝ) / (ν + 1)) - 1))))
      (Set.Iio 0) (Set.Ioo 0 (1 / (√ν * betaReal (1 / 2) (ν / 2)))) :=
  (isLegendrePairOn_studentTCDF_signed hν (Or.inr rfl) (Set.Iio 0) fun _ ↦ by simp).congr_dual
    fun _ _ ↦ by simp only [neg_one_mul]
private lemma studentT2_norm_eq : √2 * betaReal (1 / 2) (2 / 2) = 2 * √2 := by
  rw [betaReal_eq_gamma_mul_div one_half_pos (by norm_num), show (2 : ℝ) / 2 = 1 by norm_num,
    Real.Gamma_one, mul_one, Real.Gamma_add_one one_half_pos.ne']
  field_simp [(Real.Gamma_pos_of_pos one_half_pos).ne']
private lemma studentT2_inv_norm_eq : 1 / (√2 * betaReal (1 / 2) (2 / 2)) = √2 / 4 := by
  rw [studentT2_norm_eq]; field_simp [(by positivity : √2 ≠ 0)]; rw [Real.sq_sqrt zero_le_two]; ring
/-- Entry V.9 (positive branch): `studentT2CDF` on `(0, ∞)` with slope domain `(0, √2 / 4)`. -/
theorem isLegendrePairOn_studentT2CDF_Ioi :
    IsLegendrePairOn studentT2CDF
      (fun m ↦ -(1 / 2) * ((1 - 2 * m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) + 1))
      (Set.Ioi 0) (Set.Ioo 0 (√2 / 4)) := by
  have hcdf : studentTCDF 2 = studentT2CDF := funext fun x ↦ by
    simp only [studentTCDF_apply, studentT2CDF_apply, ← one_div, studentT2_inv_norm_eq]; norm_num
  have h := isLegendrePairOn_studentTCDF_Ioi two_pos; rw [hcdf, studentT2_inv_norm_eq] at h
  refine h.congr_dual fun m hm ↦ ?_
  have hm0 : 0 < m := hm.1; have hm13 : 0 < m ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm0 _
  have hmsq : (m ^ ((1 : ℝ) / 3)) ^ 2 = m ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm0.le]; norm_num
  have h2s2 : (2 * √2) ^ ((2 : ℝ) / 3) = 2 := by
    rw [show 2 * √2 = (2 : ℝ) ^ ((3 : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos,
        Real.rpow_one], ← Real.rpow_mul zero_le_two]; norm_num
  have h12m : 0 < 1 - 2 * m ^ ((2 : ℝ) / 3) := by
    have hlt := Real.rpow_lt_rpow hm0.le hm.2 (by norm_num : (0 : ℝ) < 2 / 3)
    rw [← studentT2_inv_norm_eq, studentT2_norm_eq, one_div, Real.inv_rpow (by positivity),
      h2s2] at hlt; linarith
  have hxInv : √(2 * (1 / (m * (√2 * betaReal (1 / 2) (2 / 2))) ^ ((2 : ℝ) / (2 + 1)) - 1)) =
      √(1 - 2 * m ^ ((2 : ℝ) / 3)) / m ^ ((1 : ℝ) / 3) := by
    rw [studentT2_norm_eq, show (2 : ℝ) / (2 + 1) = (2 : ℝ) / 3 by norm_num,
      Real.mul_rpow hm0.le (by positivity), h2s2,
      show 2 * (1 / (m ^ ((2 : ℝ) / 3) * 2) - 1) =
        (1 - 2 * m ^ ((2 : ℝ) / 3)) / (m ^ ((1 : ℝ) / 3)) ^ 2 by rw [hmsq]; field_simp [hm13.ne'],
      Real.sqrt_div h12m.le, Real.sqrt_sq hm13.le]
  dsimp only; rw [hxInv, studentT2CDF_eq_closed_form]
  have hbase : 1 + (√(1 - 2 * m ^ ((2 : ℝ) / 3)) / m ^ ((1 : ℝ) / 3)) ^ 2 / 2 =
      ((1 / √2) * (m ^ ((1 : ℝ) / 3))⁻¹) ^ 2 := by
    rw [div_pow, Real.sq_sqrt h12m.le]
    field_simp [hm13.ne', (by positivity : √2 ≠ 0)]; rw [hmsq, Real.sq_sqrt zero_le_two]; ring
  rw [hbase, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; push_cast
  rw [show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by ring, Real.rpow_neg_one, mul_inv, inv_div, div_one,
    inv_inv, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h12m, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  have hmsplit : m = (m ^ ((1 : ℝ) / 3)) ^ 2 * m ^ ((1 : ℝ) / 3) := by
    rw [hmsq, ← Real.rpow_add hm0]; norm_num
  nth_rw 1 [hmsplit]; field_simp [hm13.ne']; rw [hmsq, Real.sq_sqrt zero_le_two]; ring
/-- Entry V.9 (negative branch): `studentT2CDF` on `(-∞, 0)` with slope domain `(0, √2 / 4)`. -/
theorem isLegendrePairOn_studentT2CDF_Iio :
    IsLegendrePairOn studentT2CDF
      (fun m ↦ (1 / 2) * ((1 - 2 * m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) - 1))
      (Set.Iio 0) (Set.Ioo 0 (√2 / 4)) := by
  have h := isLegendrePairOn_studentT2CDF_Ioi.one_sub_comp_neg; rw [preimage_neg_Ioi, neg_zero] at h
  exact (h.congr_dual fun m _ ↦ by ring).congr_primal isOpen_Iio fun x _ ↦ by
    simp only [studentT2CDF_eq_closed_form, neg_sq]; ring
/-! ### Entries V.11–V.13: Exponential and Logarithmic Integrals -/
private lemma exp_one_lt_exp_div_of_pos_ne_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    Real.exp 1 < Real.exp x / x := by
  have hlt : x < Real.exp (x - 1) := by simpa using Real.add_one_lt_exp (sub_ne_zero.mpr hx1)
  rw [Real.exp_sub, lt_div_iff₀ (Real.exp_pos 1)] at hlt; rw [lt_div_iff₀ hx0]; linarith
private lemma neg_inv_mem_Ioo_of_exp_one_lt {m : ℝ} (hm : Real.exp 1 < m) :
    -1 / m ∈ Set.Ioo (-Real.exp (-1)) 0 := by
  refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) ((Real.exp_pos 1).trans hm)⟩
  rw [neg_div, neg_lt_neg_iff, Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) hm
private lemma exp_neg_div_neg_eq_of_mul_exp {m w : ℝ} (hm0 : m ≠ 0) (hw0 : w ≠ 0)
    (hw : w * Real.exp w = -1 / m) : Real.exp (-w) / (-w) = m := by
  have hmul : -m * (w * Real.exp w) = 1 := by rw [hw]; field_simp [hm0]
  rw [Real.exp_neg]; field_simp [hw0, Real.exp_ne_zero w]; linarith
private lemma neg_one_div_exp_div_eq {x : ℝ} (hx : x ≠ 0) :
    -1 / (Real.exp x / x) = -x * Real.exp (-x) := by
  rw [Real.exp_neg]; field_simp [hx, Real.exp_ne_zero x]
/-- Entry V.11 (negative branch): `cauchyExpIntegral` on `(-∞, 0)`, slope domain `(-∞, 0)`. -/
theorem isLegendrePairOn_cauchyExpIntegral_Iio :
    IsLegendrePairOn Real.cauchyExpIntegral
      (fun m ↦ -m * Real.lambertW (-1 / m) - Real.cauchyExpIntegral (-Real.lambertW (-1 / m)))
      (Set.Iio 0) (Set.Iio 0) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.exp x / x) (xInv := fun m ↦ -Real.lambertW (-1 / m))
    (fun x hx ↦ Real.hasDerivAt_cauchyExpIntegral (Set.mem_Iio.mp hx).ne)
    (fun x hx ↦ div_neg_of_pos_of_neg (Real.exp_pos x) hx)
    (fun m hm ↦ neg_lt_zero.mpr (Real.lambertW_pos (div_pos_of_neg_of_neg (by norm_num) hm)))
    (fun x hx ↦ by
      rw [neg_one_div_exp_div_eq (Set.mem_Iio.mp hx).ne,
        Real.lambertW_mul_exp_self (by linarith [Set.mem_Iio.mp hx]), neg_neg])
    (fun m hm ↦ exp_neg_div_neg_eq_of_mul_exp (Set.mem_Iio.mp hm).ne
      (Real.lambertW_pos (div_pos_of_neg_of_neg (by norm_num) hm)).ne'
      (Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1),
        (div_pos_of_neg_of_neg (by norm_num) hm : 0 < -1 / m)]))) (fun m _ ↦ by ring)
/-- Entry V.11 (middle branch): `Real.cauchyExpIntegral` on `(0, 1)` with slope domain `(e, ∞)`. -/
theorem isLegendrePairOn_cauchyExpIntegral_Ioo :
    IsLegendrePairOn Real.cauchyExpIntegral
      (fun m ↦ -m * Real.lambertW (-1 / m) - Real.cauchyExpIntegral (-Real.lambertW (-1 / m)))
      (Set.Ioo 0 1) (Set.Ioi (Real.exp 1)) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.exp x / x) (xInv := fun m ↦ -Real.lambertW (-1 / m))
    (fun x hx ↦ Real.hasDerivAt_cauchyExpIntegral hx.1.ne')
    (fun x hx ↦ exp_one_lt_exp_div_of_pos_ne_one hx.1 hx.2.ne)
    (fun m hm ↦ by
      obtain ⟨hlo, _⟩ := neg_inv_mem_Ioo_of_exp_one_lt hm
      have hgt : -1 < Real.lambertW (-1 / m) := Real.lambertW_neg_one_lt hlo
      have hlt : Real.lambertW (-1 / m) < 0 := by
        by_contra hge; push Not at hge; linarith [(Real.lambertW_nonneg_iff hlo.le).mp hge]
      exact ⟨by linarith, by linarith⟩)
    (fun x hx ↦ by
      rw [neg_one_div_exp_div_eq hx.1.ne',
        Real.lambertW_mul_exp_self (by linarith [hx.2]), neg_neg])
    (fun m hm ↦ by
      obtain ⟨hlo, hhi⟩ := neg_inv_mem_Ioo_of_exp_one_lt hm
      have hW := Real.lambertW_mul_exp hlo.le
      exact exp_neg_div_neg_eq_of_mul_exp ((Real.exp_pos 1).trans hm).ne'
        (fun hz ↦ by rw [hz, zero_mul] at hW; exact hhi.ne hW.symm) hW) (fun m _ ↦ by ring)
/-- Entry V.11 (right branch): `Real.cauchyExpIntegral` on `(1, ∞)` with slope domain `(e, ∞)`. -/
theorem isLegendrePairOn_cauchyExpIntegral_Ioi :
    IsLegendrePairOn Real.cauchyExpIntegral
      (fun m ↦ -m * Real.lambertWm1 (-1 / m) - Real.cauchyExpIntegral (-Real.lambertWm1 (-1 / m)))
      (Set.Ioi 1) (Set.Ioi (Real.exp 1)) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.exp x / x) (xInv := fun m ↦ -Real.lambertWm1 (-1 / m))
    (fun x hx ↦ Real.hasDerivAt_cauchyExpIntegral (zero_lt_one.trans hx).ne')
    (fun x hx ↦ exp_one_lt_exp_div_of_pos_ne_one (zero_lt_one.trans hx) (ne_of_gt hx))
    (fun m hm ↦ by
      have hlt := Real.lambertWm1_lt_neg_one (neg_inv_mem_Ioo_of_exp_one_lt hm)
      rw [Set.mem_Ioi]; linarith)
    (fun x hx ↦ by
      rw [neg_one_div_exp_div_eq (zero_lt_one.trans hx).ne',
        Real.lambertWm1_mul_exp_self (by linarith [Set.mem_Ioi.mp hx]), neg_neg])
    (fun m hm ↦ exp_neg_div_neg_eq_of_mul_exp ((Real.exp_pos 1).trans hm).ne'
      (Real.lambertWm1_ne_zero (Set.Ioo_subset_Ico_self (neg_inv_mem_Ioo_of_exp_one_lt hm)))
      (Real.lambertWm1_mul_exp (Set.Ioo_subset_Ico_self (neg_inv_mem_Ioo_of_exp_one_lt hm))))
    (fun m _ ↦ by ring)
/-- Entry V.12 (left branch): `Real.pvLogIntegral` on `(0, 1)` with slope domain `(-∞, 0)`. -/
theorem isLegendrePairOn_pvLogIntegral_Ioo :
    IsLegendrePairOn Real.pvLogIntegral
      (fun m ↦ m * Real.exp (1 / m) - Real.pvLogIntegral (Real.exp (1 / m)))
      (Set.Ioo 0 1) (Set.Iio 0) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (Real.log x)⁻¹) (xInv := fun m ↦ Real.exp (1 / m))
    (fun _ hx ↦ Real.hasDerivAt_pvLogIntegral hx.1 hx.2.ne)
    (fun _ hx ↦ inv_neg''.mpr (Real.log_neg hx.1 hx.2))
    (fun _ hm ↦ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_pos_of_neg one_pos hm)⟩)
    (fun _ hx ↦ by rw [one_div, inv_inv, Real.exp_log hx.1])
    (fun _ _ ↦ by rw [Real.log_exp, inv_div, div_one]) (fun _ _ ↦ rfl)
/-- Entry V.12 (right branch): `Real.pvLogIntegral` on `(1, ∞)` with slope domain `(0, ∞)`. -/
theorem isLegendrePairOn_pvLogIntegral_Ioi :
    IsLegendrePairOn Real.pvLogIntegral
      (fun m ↦ m * Real.exp (1 / m) - Real.pvLogIntegral (Real.exp (1 / m)))
      (Set.Ioi 1) (Set.Ioi 0) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (Real.log x)⁻¹) (xInv := fun m ↦ Real.exp (1 / m))
    (fun _ hx ↦ Real.hasDerivAt_pvLogIntegral (zero_lt_one.trans hx) (ne_of_gt hx))
    (fun _ hx ↦ inv_pos.mpr (Real.log_pos hx))
    (fun _ hm ↦ Real.one_lt_exp_iff.mpr (div_pos one_pos hm))
    (fun _ hx ↦ by rw [one_div, inv_inv, Real.exp_log (zero_lt_one.trans hx)])
    (fun _ _ ↦ by rw [Real.log_exp, inv_div, div_one]) (fun _ _ ↦ rfl)
/-- V.12 companion: `m * exp (1 / m) - li (exp (1 / m)) = m * exp (1 / m) - Ei (1 / m)`. -/
theorem pvLogIntegral_dual_eq_sub_cauchyExpIntegral (m : ℝ) :
    m * Real.exp (1 / m) - Real.pvLogIntegral (Real.exp (1 / m)) =
      m * Real.exp (1 / m) - Real.cauchyExpIntegral (1 / m) := by
  rw [Real.pvLogIntegral_eq_cauchyExpIntegral_log, Real.log_exp]
/-- Entry V.13: `TauCeti.Real.logIntegral` (`Li`) on `(1, ∞)` with slope domain `(0, ∞)`. -/
theorem isLegendrePairOn_logIntegral_Ioi :
    IsLegendrePairOn TauCeti.Real.logIntegral
      (fun m ↦ m * Real.exp (1 / m) - TauCeti.Real.logIntegral (Real.exp (1 / m)))
      (Set.Ioi 1) (Set.Ioi 0) := by
  have hshift := (isLegendrePairOn_pvLogIntegral_Ioi.sub_const (Real.pvLogIntegral 2)).congr_primal
    isOpen_Ioi (f₂ := TauCeti.Real.logIntegral) fun _ hx ↦ by
      simp only; linarith [Real.pvLogIntegral_sub_logIntegral_eq hx]
  exact hshift.congr_dual fun _ hm ↦ by
    simp only; linarith [Real.pvLogIntegral_sub_logIntegral_eq
      (Real.one_lt_exp_iff.mpr (div_pos one_pos hm))]
/-- Companion identity for Entry V.13 (`m > 0`) in terms of `li`. -/
theorem logIntegral_dual_eq_sub_pvLogIntegral {m : ℝ} (hm : 0 < m) :
    m * Real.exp (1 / m) - TauCeti.Real.logIntegral (Real.exp (1 / m)) =
      m * Real.exp (1 / m) - Real.pvLogIntegral (Real.exp (1 / m)) + Real.pvLogIntegral 2 := by
  linarith [Real.pvLogIntegral_sub_logIntegral_eq (Real.one_lt_exp_iff.mpr (div_pos one_pos hm))]
/-- Companion identity for Entry V.13 (`m > 0`) in terms of `Ei`. -/
theorem logIntegral_dual_eq_sub_cauchyExpIntegral {m : ℝ} (hm : 0 < m) :
    m * Real.exp (1 / m) - TauCeti.Real.logIntegral (Real.exp (1 / m)) =
      m * Real.exp (1 / m) - Real.cauchyExpIntegral (1 / m) +
        Real.cauchyExpIntegral (Real.log 2) := by
  linarith [logIntegral_dual_eq_sub_pvLogIntegral hm, pvLogIntegral_dual_eq_sub_cauchyExpIntegral m,
    Real.pvLogIntegral_eq_cauchyExpIntegral_log 2]
/-! ### Entries V.14–V.15: Incomplete Elliptic Integrals of the First and Second Kinds -/
/-- Incomplete elliptic integral of the first kind `F(x; k) = ∫_0^x (√(1 - k² sin² t))⁻¹ dt`. -/
def ellipticF (x k : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (√(1 - k ^ 2 * Real.sin t ^ 2))⁻¹
theorem ellipticF_def (x k : ℝ) :
    ellipticF x k = ∫ t in (0 : ℝ)..x, (√(1 - k ^ 2 * Real.sin t ^ 2))⁻¹ := by rfl
@[simp, grind =] theorem ellipticF_apply (x k : ℝ) :
    ellipticF x k = ∫ t in (0 : ℝ)..x, (√(1 - k ^ 2 * Real.sin t ^ 2))⁻¹ := by rfl
/-- Incomplete elliptic integral of the second kind `E(x; k) = ∫_0^x √(1 - k² sin² t) dt`. -/
def ellipticE (x k : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, √(1 - k ^ 2 * Real.sin t ^ 2)
theorem ellipticE_def (x k : ℝ) :
    ellipticE x k = ∫ t in (0 : ℝ)..x, √(1 - k ^ 2 * Real.sin t ^ 2) := by rfl
@[simp, grind =] theorem ellipticE_apply (x k : ℝ) :
    ellipticE x k = ∫ t in (0 : ℝ)..x, √(1 - k ^ 2 * Real.sin t ^ 2) := by rfl
private lemma one_sub_k_sq_sin_sq_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (t : ℝ) :
    0 < 1 - k ^ 2 * Real.sin t ^ 2 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  nlinarith [Real.sin_sq_le_one t, sq_nonneg (Real.sin t), sq_nonneg k]
private lemma elliptic_sqrt_bounds {k x : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    √(1 - k ^ 2 * Real.sin x ^ 2) ∈ Set.Ioo (√(1 - k ^ 2)) 1 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hsin_lt1 : Real.sin x < 1 := Real.sin_pi_div_two ▸
    Real.strictMonoOn_sin ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hx.2
  have hsin_sq : Real.sin x ^ 2 < 1 := by nlinarith
  refine ⟨Real.sqrt_lt_sqrt (sub_pos.mpr hk2).le (by nlinarith [sq_pos_of_pos hk0]), ?_⟩
  simpa using Real.sqrt_lt_sqrt (one_sub_k_sq_sin_sq_pos hk0 hk1 x).le
    (by nlinarith [sq_pos_of_pos hk0, sq_pos_of_pos hsin_pos] : 1 - k ^ 2 * Real.sin x ^ 2 < 1)
private lemma elliptic_arcsin_arg_mem {k m : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hm_lo : √(1 - k ^ 2) < m) (hm_hi : m < 1) : √(1 - m ^ 2) / k ∈ Set.Ioo 0 1 := by
  have h1k2 : 0 < 1 - k ^ 2 := by nlinarith
  have hm0 : 0 < m := (Real.sqrt_pos.mpr h1k2).trans hm_lo
  have h1m2 : 0 < 1 - m ^ 2 := by nlinarith
  have hsq_eq := Real.sq_sqrt h1k2.le
  refine ⟨div_pos (Real.sqrt_pos.mpr h1m2) hk0, ?_⟩
  rw [div_lt_one hk0, ← Real.sqrt_sq hk0.le]
  exact Real.sqrt_lt_sqrt h1m2.le (by nlinarith [Real.sqrt_nonneg (1 - k ^ 2)])
private lemma ellipticF_arcsin_arg_mem {k m : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hm : m ∈ Set.Ioo 1 ((√(1 - k ^ 2))⁻¹)) : √(m ^ 2 - 1) / (m * k) ∈ Set.Ioo 0 1 := by
  have hm0 : 0 < m := zero_lt_one.trans hm.1
  have harg := elliptic_arcsin_arg_mem hk0 hk1
    ((lt_inv_comm₀ hm0 (Real.sqrt_pos.mpr (by nlinarith : 0 < 1 - k ^ 2))).mp hm.2)
    (inv_lt_one_of_one_lt₀ hm.1)
  have hnum : √(1 - (m⁻¹) ^ 2) / k = √(m ^ 2 - 1) / (m * k) := by
    rw [show 1 - (m⁻¹) ^ 2 = (√(m ^ 2 - 1) / m) ^ 2 by
      rw [inv_pow, div_pow, Real.sq_sqrt (by nlinarith [hm.1])]; field_simp [hm0.ne'],
      Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hm0.le), div_div]
  rwa [hnum] at harg
/-- Entry V.14: `F(x; k)` on `(0, π / 2)` with slope domain `(1, (√(1 - k²))⁻¹)` (`0 < k < 1`). -/
theorem isLegendrePairOn_ellipticF {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IsLegendrePairOn (fun x ↦ ellipticF x k)
      (fun m ↦ m * Real.arcsin (√(m ^ 2 - 1) / (m * k)) -
        ellipticF (Real.arcsin (√(m ^ 2 - 1) / (m * k))) k)
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioo 1 ((√(1 - k ^ 2))⁻¹)) := by
  have hcont : Continuous fun t : ℝ ↦ (√(1 - k ^ 2 * Real.sin t ^ 2))⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ ↦ √(1 - k ^ 2 * Real.sin t ^ 2)).inv₀
      fun t ↦ (Real.sqrt_pos.mpr (one_sub_k_sq_sin_sq_pos hk0 hk1 t)).ne'
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := fun x ↦ (√(1 - k ^ 2 * Real.sin x ^ 2))⁻¹)
    (xInv := fun m ↦ Real.arcsin (√(m ^ 2 - 1) / (m * k)))
    (fun x _ ↦ (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt)
    (fun x hx ↦ by
      obtain ⟨hlo, hhi⟩ := elliptic_sqrt_bounds hk0 hk1 hx
      exact ⟨(one_lt_inv₀ (Real.sqrt_pos.mpr (one_sub_k_sq_sin_sq_pos hk0 hk1 x))).mpr hhi,
        inv_strictAnti₀ (Real.sqrt_pos.mpr (by nlinarith : 0 < 1 - k ^ 2)) hlo⟩)
    (fun _ hm ↦ ⟨Real.arcsin_pos.mpr (ellipticF_arcsin_arg_mem hk0 hk1 hm).1,
      Real.arcsin_lt_pi_div_two.mpr (ellipticF_arcsin_arg_mem hk0 hk1 hm).2⟩)
    (fun x hx ↦ by
      have hsin_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
      have hrad := one_sub_k_sq_sin_sq_pos hk0 hk1 x
      rw [show ((√(1 - k ^ 2 * Real.sin x ^ 2))⁻¹) ^ 2 - 1 =
          (k * Real.sin x / √(1 - k ^ 2 * Real.sin x ^ 2)) ^ 2 by
          rw [inv_pow, div_pow, Real.sq_sqrt hrad.le]; field_simp [hrad.ne']; ring,
        Real.sqrt_sq (div_nonneg (mul_nonneg hk0.le hsin_pos.le) (Real.sqrt_nonneg _)),
        show (k * Real.sin x / √(1 - k ^ 2 * Real.sin x ^ 2)) /
          ((√(1 - k ^ 2 * Real.sin x ^ 2))⁻¹ * k) = Real.sin x by
            field_simp [(Real.sqrt_pos.mpr hrad).ne', hk0.ne'],
        Real.arcsin_sin (by linarith [hx.1, Real.pi_pos]) hx.2.le])
    (fun m hm ↦ by
      have hm0 : 0 < m := zero_lt_one.trans hm.1
      have harg := ellipticF_arcsin_arg_mem hk0 hk1 hm
      rw [Real.sin_arcsin (by linarith [harg.1]) harg.2.le, div_pow,
        Real.sq_sqrt (by nlinarith [hm.1]),
        show 1 - k ^ 2 * ((m ^ 2 - 1) / (m * k) ^ 2) = (m⁻¹) ^ 2 by field_simp; ring,
        Real.sqrt_sq (inv_nonneg.mpr hm0.le), inv_inv]) (fun _ _ ↦ rfl)
/-- Entry V.15: `E(x; k)` on `(0, π / 2)` with slope domain `(√(1 - k²), 1)` (`0 < k < 1`). -/
theorem isLegendrePairOn_ellipticE {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IsLegendrePairOn (fun x ↦ ellipticE x k)
      (fun m ↦ m * Real.arcsin (√(1 - m ^ 2) / k) - ellipticE (Real.arcsin (√(1 - m ^ 2) / k)) k)
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioo (√(1 - k ^ 2)) 1) := by
  have hcont : Continuous fun t : ℝ ↦ √(1 - k ^ 2 * Real.sin t ^ 2) := by fun_prop
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := fun x ↦ √(1 - k ^ 2 * Real.sin x ^ 2))
    (xInv := fun m ↦ Real.arcsin (√(1 - m ^ 2) / k))
    (fun x _ ↦ (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt)
    (fun x hx ↦ elliptic_sqrt_bounds hk0 hk1 hx)
    (fun _ hm ↦ ⟨Real.arcsin_pos.mpr (elliptic_arcsin_arg_mem hk0 hk1 hm.1 hm.2).1,
      Real.arcsin_lt_pi_div_two.mpr (elliptic_arcsin_arg_mem hk0 hk1 hm.1 hm.2).2⟩)
    (fun x hx ↦ by
      have hsin_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
      rw [Real.sq_sqrt (one_sub_k_sq_sin_sq_pos hk0 hk1 x).le, sub_sub_cancel,
        Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk0.le, Real.sqrt_sq hsin_pos.le,
        mul_div_cancel_left₀ _ hk0.ne', Real.arcsin_sin (by linarith [hx.1, Real.pi_pos]) hx.2.le])
    (fun m hm ↦ by
      have hm0 : 0 < m := (Real.sqrt_pos.mpr (by nlinarith : 0 < 1 - k ^ 2)).trans hm.1
      have harg := elliptic_arcsin_arg_mem hk0 hk1 hm.1 hm.2
      rw [Real.sin_arcsin (by linarith [harg.1]) harg.2.le, div_pow,
        Real.sq_sqrt (by nlinarith [hm.2]), mul_div_cancel₀ _ (pow_ne_zero 2 hk0.ne'),
        sub_sub_cancel, Real.sqrt_sq hm0.le]) (fun _ _ ↦ rfl)
end Papers.arxiv_2208_05043.LegendreTransform

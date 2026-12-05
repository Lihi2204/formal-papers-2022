module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nafy Ngom, Aladji Babacar Niang, Soumaila
   Dembele, Gane Samb Lo, "Elements of Randoms Analysis about the Gamma Generalized Hyperbolic
   Distribution Levy Stochastic Process", arXiv:2212.06268 (v1), https://arxiv.org/abs/2212.06268.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import PaperLib.Probability.LevyProcess.InfinitelyDivisible
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2212_06268.InfinitelyDivisible
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Generalized Hyperbolic Distributions, Characteristic Functions, and Gamma-GH Moments

This module formalizes Subsection 1.2 of Nafy Ngom, Aladji Babacar Niang, Soumaila Dembelé, and
Gane Samb Lo, *Elements of Random Analysis about the Gamma Generalized Hyperbolic Distribution Lévy
Stochastic Process* (`arXiv:2212.06268v1`), together with the exact centered absolute, quadratic,
and fourth-order moments of the gamma generalized hyperbolic distribution used in Sections 2 and 3,
under standard Lean axioms.

## Main declarations

* **Normal variance mixtures, diffeomorphism, and GIG normalizing constants**: `nvmMeasure`,
  `hasLaw_nvmMeasure_of_indepFun`, `nvmMeasure_eq_bind`, `nvmTransform`, `nvmTransformInv`,
  `bijOn_nvmTransform`, `contDiffOn_nvmTransform`, `contDiffOn_nvmTransformInv`,
  `map_nvmTransform_prod_eq_withDensity`, `nvmMeasure_zero_one_eq_withDensity`, `gigIntegral`,
  `integrableOn_gigIntegrand_Ioi_iff`, `gigIntegral_zero_right`, `invGammaIntegral`,
  `invGammaIntegral_eq`, `integral_rpow_neg_add_one_exp_neg_inv`, `inv_gigIntegral_eq_besselK`,
  `besselK_eq_mul_gigIntegral`.
* **Generalized hyperbolic laws, transforms, infinite divisibility, and moments**:
  `gammaGHMeasure`, `igGHMeasure`, `gigGHMeasure`, `gammaGHMeasure_eq_withDensity`,
  `igGHMeasure_eq_withDensity`, `gigGHMeasure_eq_withDensity`, `charFun_nvmMeasure`,
  `laplaceTransform_gammaMeasure`, `laplaceTransform_inverseGammaMeasure`,
  `laplaceTransform_gigMeasure`, `convolutionPower_nvmMeasure_div`,
  `isInfinitelyDivisible_nvmMeasure`, `charFun_gammaGHMeasure`,
  `gammaGHMeasure_conv_gammaGHMeasure`, `isInfinitelyDivisible_gammaGHMeasure`,
  `integrable_abs_gammaGHMeasure`, `memLp_id_gammaGHMeasure_four`, `integral_id_gammaGHMeasure`,
  `integral_abs_gammaGHMeasure_zero`, `integral_sq_gammaGHMeasure_zero`,
  `integral_pow_four_gammaGHMeasure_zero`, `variance_id_gammaGHMeasure`.

## Source correspondence

* `2022_12_10_gmma-ghd-levy_stocchastic_process_NafyNiangSouma.tex`:
  Subsection 1.2 (`\label{ss_01_02}`, lines 152–364);
  Sections 2 and 3 (lines 497–501, 642, 765, 771).

## Formalization Notes

In `arXiv:2212.06268v1`, Subsection 1.2 contains five typographical discrepancies in auxiliary
normalizing-constant and unit-scale density formulas (none affecting `\eqref{gammagh-fchaf}` or
later sections):
1. Line 202 writes $b^{-a} (b c)^{a / 2}$ in place of $b^a (b c)^{-a / 2}$ in $1 / C(a, b, c)$
   (`inv_gigIntegral_eq_besselK`, `inv_gigIntegral_ne_paper_line202`).
2. Line 209 writes $(b c)^{a / b}$ in place of $(b c)^{a / 2}$ in the integral formula for
   $K_a((b c)^{1 / 2})$ (`besselK_eq_mul_gigIntegral`, `besselK_ne_paper_line209`).
3. Lines 250–252 write $e^{-c / (2 x)}$ instead of $e^{-1 / x}$ inside $\Gamma^-(a)$, making
   $D(a, c) = (c / 2)^{-a} \Gamma^-(a)$ fail for $c \neq 2$ (`invGammaIntegral_eq`,
   `invGammaIntegral_ne_paper_line250`).
4. Line 293 writes $(u^{-2} + 2\beta)^{-(a + 1 / 2)}$ instead of $(u^2 + 2\beta)^{-(a + 1 / 2)}$
   in $f_{\mathrm{ig}, Z W^{1 / 2}}(u)$ (already corrected in line 311); see
   `nvmMeasure_zero_one_inverseGammaMeasure_eq_withDensity` and `not_integrable_paper_line293`.
5. Line 297 retains $1 / \sigma$ in the unit-scale density $f_{\mathrm{gig}, Z W^{1 / 2}}(u)$,
   which integrates to $1 / \sigma$ rather than $1$
   (`nvmMeasure_zero_one_gigMeasure_eq_withDensity`, `integral_paper_line297_witness_ne_one`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2212_06268

/-! ### Subsection 1.2: Normal variance mixtures and diffeomorphic PDF representation -/

/-- Normal variance mixture law of `μ + σ * Z * √W` with `Z ~ N(0, 1)` independent of `W ~ νW`. -/
def nvmMeasure (μ σ : ℝ) (νW : Measure ℝ) : Measure ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod νW).map (fun p : ℝ × ℝ ↦ μ + σ * p.1 * Real.sqrt p.2)

theorem nvmMeasure_def (μ σ : ℝ) (νW : Measure ℝ) :
    nvmMeasure μ σ νW = ((ProbabilityTheory.gaussianReal 0 1).prod νW).map
      (fun p : ℝ × ℝ ↦ μ + σ * p.1 * Real.sqrt p.2) := by rfl

instance isProbabilityMeasure_nvmMeasure (μ σ : ℝ) (νW : Measure ℝ) [IsProbabilityMeasure νW] :
    IsProbabilityMeasure (nvmMeasure μ σ νW) := by
  rw [nvmMeasure_def]; infer_instance

/-- If `Z ~ N(0, 1)` and `W ~ νW` are independent on `(Ω, P)`, then `μ + σ * Z * √W` has law
`nvmMeasure μ σ νW`. -/
theorem hasLaw_nvmMeasure_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : Ω → ℝ} (μ σ : ℝ) {νW : Measure ℝ}
    (hZ : HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P)
    (hW : HasLaw W νW P) (hZW : IndepFun Z W P) :
    HasLaw (fun ω ↦ μ + σ * Z ω * Real.sqrt (W ω)) (nvmMeasure μ σ νW) P := by
  let := hZ.isProbabilityMeasure
  exact (hasLaw_map (X := fun p : ℝ × ℝ ↦ μ + σ * p.1 * Real.sqrt p.2) (by fun_prop)).comp
    (hZW.hasLaw_prod hZ hW)

/-- Affine pushforward `nvmMeasure μ σ νW = (nvmMeasure 0 1 νW).map (fun u ↦ μ + σ * u)`. -/
theorem nvmMeasure_eq_map (μ σ : ℝ) (νW : Measure ℝ) :
    nvmMeasure μ σ νW = (nvmMeasure 0 1 νW).map (fun u : ℝ ↦ μ + σ * u) := by
  rw [nvmMeasure_def, nvmMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext p; simp [mul_assoc]

/-- Translation of `nvmMeasure` by adding a constant shifts `μ`. -/
theorem nvmMeasure_map_add_const (μ σ c : ℝ) (νW : Measure ℝ) :
    (nvmMeasure μ σ νW).map (fun x : ℝ ↦ x + c) = nvmMeasure (μ + c) σ νW := by
  rw [nvmMeasure_def, nvmMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext p; simp; ring

/-- Translation of `nvmMeasure` by subtracting a constant shifts `μ`. -/
theorem nvmMeasure_map_sub_const (μ σ c : ℝ) (νW : Measure ℝ) :
    (nvmMeasure μ σ νW).map (fun x : ℝ ↦ x - c) = nvmMeasure (μ - c) σ νW := by
  simpa [sub_eq_add_neg] using nvmMeasure_map_add_const μ σ (-c) νW

private theorem measurable_gaussianReal_kernel (μ σ : ℝ) :
    Measurable fun w : ℝ ↦ ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2 * w)) :=
  ProbabilityTheory.measurable_gaussianReal.comp (measurable_const.prodMk (by fun_prop))

/-- Kernel-bind representation of `nvmMeasure μ σ νW` when `νW((-∞, 0)) = 0`. -/
theorem nvmMeasure_eq_bind (μ σ : ℝ) {νW : Measure ℝ} [SFinite νW] (hνW : νW (Iio 0) = 0) :
    nvmMeasure μ σ νW =
      νW.bind (fun w ↦ ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2 * w))) := by
  ext s hs
  rw [nvmMeasure_def, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply_symm ((by fun_prop : Measurable _) hs),
    Measure.bind_apply hs (measurable_gaussianReal_kernel μ σ).aemeasurable]
  refine lintegral_congr_ae ((ae_nonneg_of_Iio_zero_eq_zero hνW).mono fun w hw ↦ ?_)
  have hmap1 := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (σ * Real.sqrt w)
  have hv : NNReal.mk ((σ * Real.sqrt w) ^ 2) (sq_nonneg _) * 1 = Real.toNNReal (σ ^ 2 * w) := by
    ext; simp [mul_pow, Real.sq_sqrt hw, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hw)]
  rw [mul_zero, hv] at hmap1
  have hmap2 := ProbabilityTheory.gaussianReal_map_const_add (μ := 0)
    (v := Real.toNNReal (σ ^ 2 * w)) μ
  rw [zero_add, ← hmap1, Measure.map_map (by fun_prop) (by fun_prop)] at hmap2
  dsimp only
  rw [← hmap2, Measure.map_apply (by fun_prop) hs]
  have hpre : (fun x : ℝ ↦ (x, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ μ + σ * p.1 * Real.sqrt p.2) ⁻¹' s) =
      ((fun x : ℝ ↦ μ + x) ∘ (fun x : ℝ ↦ σ * Real.sqrt w * x)) ⁻¹' s := by
    ext z; simp only [mem_preimage, Function.comp_apply, show μ + σ * z * Real.sqrt w =
      μ + σ * Real.sqrt w * z by ring]
  rw [hpre]

/-- Forward change-of-variables map `h(z, w) = (z * √w, w)` on `ℝ × (0, ∞)`. -/
def nvmTransform (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * Real.sqrt p.2, p.2)

theorem nvmTransform_def (p : ℝ × ℝ) : nvmTransform p = (p.1 * Real.sqrt p.2, p.2) := by rfl

@[simp, grind =]
theorem nvmTransform_apply (z w : ℝ) : nvmTransform (z, w) = (z * Real.sqrt w, w) := by rfl

/-- Inverse change-of-variables map `h⁻¹(u, v) = (u / √v, v)` on `ℝ × (0, ∞)`. -/
def nvmTransformInv (q : ℝ × ℝ) : ℝ × ℝ := (q.1 / Real.sqrt q.2, q.2)

theorem nvmTransformInv_def (q : ℝ × ℝ) : nvmTransformInv q = (q.1 / Real.sqrt q.2, q.2) := by rfl

@[simp, grind =]
theorem nvmTransformInv_apply (u v : ℝ) : nvmTransformInv (u, v) = (u / Real.sqrt v, v) := by rfl

theorem mapsTo_nvmTransform :
    MapsTo nvmTransform ((univ : Set ℝ) ×ˢ Ioi 0) ((univ : Set ℝ) ×ˢ Ioi 0) :=
  fun _ hp ↦ ⟨trivial, hp.2⟩

theorem mapsTo_nvmTransformInv :
    MapsTo nvmTransformInv ((univ : Set ℝ) ×ˢ Ioi 0) ((univ : Set ℝ) ×ˢ Ioi 0) :=
  fun _ hq ↦ ⟨trivial, hq.2⟩

theorem leftInvOn_nvmTransform :
    LeftInvOn nvmTransformInv nvmTransform ((univ : Set ℝ) ×ˢ Ioi 0) := by
  rintro ⟨z, w⟩ ⟨-, hw : 0 < w⟩; simp [(Real.sqrt_pos.mpr hw).ne']

theorem rightInvOn_nvmTransform :
    RightInvOn nvmTransformInv nvmTransform ((univ : Set ℝ) ×ˢ Ioi 0) := by
  rintro ⟨u, v⟩ ⟨-, hv : 0 < v⟩; simp [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hv).ne']

/-- `nvmTransform` is a bijection on the open half-plane `ℝ × (0, ∞)`. -/
theorem bijOn_nvmTransform :
    IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) ∧
      BijOn nvmTransform ((univ : Set ℝ) ×ˢ Ioi 0) ((univ : Set ℝ) ×ˢ Ioi 0) :=
  ⟨isOpen_univ.prod isOpen_Ioi, mapsTo_nvmTransform, leftInvOn_nvmTransform.injOn,
    rightInvOn_nvmTransform.surjOn mapsTo_nvmTransformInv⟩

/-- `nvmTransform` is smooth (`C^∞`) on `ℝ × (0, ∞)`. -/
theorem contDiffOn_nvmTransform :
    ContDiffOn ℝ (⊤ : ℕ∞) nvmTransform ((univ : Set ℝ) ×ˢ Ioi 0) :=
  let s : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioi 0
  ((contDiff_fst.contDiffOn (s := s)).mul
    ((contDiff_snd.contDiffOn (s := s)).sqrt fun _ hp ↦ hp.2.ne')).prodMk
    (contDiff_snd.contDiffOn (s := s))

/-- `nvmTransformInv` is smooth (`C^∞`) on `ℝ × (0, ∞)`. -/
theorem contDiffOn_nvmTransformInv :
    ContDiffOn ℝ (⊤ : ℕ∞) nvmTransformInv ((univ : Set ℝ) ×ˢ Ioi 0) :=
  let s : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioi 0
  ((contDiff_fst.contDiffOn (s := s)).div
    ((contDiff_snd.contDiffOn (s := s)).sqrt fun _ hq ↦ hq.2.ne')
    (fun _ hq ↦ (Real.sqrt_pos.mpr hq.2).ne')).prodMk (contDiff_snd.contDiffOn (s := s))

/-- **Joint probability density of `(U, V) = nvmTransform (Z, W)`** on `ℝ × ℝ` when `Z ~ N(0, 1)`
is independent of `W ~ νW` and `νW` has Lebesgue density `fW` vanishing on `(-∞, 0]`. -/
theorem map_nvmTransform_prod_eq_withDensity {νW : Measure ℝ} [IsProbabilityMeasure νW]
    {fW : ℝ → ℝ} (hfW_meas : Measurable fW) (hfW_nn : ∀ v, 0 ≤ fW v)
    (hfW_zero : ∀ v ≤ 0, fW v = 0)
    (hνW : νW = volume.withDensity (fun v ↦ ENNReal.ofReal (fW v))) :
    ((ProbabilityTheory.gaussianReal 0 1).prod νW).map nvmTransform =
      (volume : Measure (ℝ × ℝ)).withDensity (fun q ↦
        if 0 < q.2 then
          ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 (q.1 * q.2 ^ (-(1 / 2 : ℝ))) *
            fW q.2 * q.2 ^ (-(1 / 2 : ℝ)))
        else 0) := by
  set g : ℝ × ℝ → ℝ≥0∞ := fun q ↦ if 0 < q.2 then
    ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 (q.1 * q.2 ^ (-(1 / 2 : ℝ))) *
      fW q.2 * q.2 ^ (-(1 / 2 : ℝ))) else 0
  have hg : Measurable g := Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const
  ext s hs
  have hmT : Measurable nvmTransform :=
    (measurable_fst.mul (Real.continuous_sqrt.measurable.comp measurable_snd)).prodMk measurable_snd
  have hm_sec : Measurable fun v : ℝ ↦
      (ProbabilityTheory.gaussianReal 0 1) ((fun x ↦ (x, v)) ⁻¹' (nvmTransform ⁻¹' s)) :=
    measurable_measure_prodMk_left (measurable_swap (hmT hs))
  rw [Measure.map_apply hmT hs, Measure.prod_apply_symm (hmT hs), hνW,
    lintegral_withDensity_eq_lintegral_mul _ hfW_meas.ennreal_ofReal hm_sec,
    withDensity_apply _ hs, Measure.volume_eq_prod, ← lintegral_indicator hs,
    lintegral_prod_symm' _ (hg.indicator hs)]
  refine lintegral_congr fun v ↦ ?_
  simp only [Pi.mul_apply]
  rcases le_or_gt v 0 with hv | hv
  · have hg0 (x : ℝ) : s.indicator g (x, v) = 0 := by simp [g, not_lt.mpr hv]
    simp [hfW_zero v hv, hg0]
  · set sv : Set ℝ := (fun u : ℝ ↦ (u, v)) ⁻¹' s
    have hsv : MeasurableSet sv := measurable_prodMk_right hs
    have hpre : (fun z : ℝ ↦ (z, v)) ⁻¹' (nvmTransform ⁻¹' s) = (Real.sqrt v * ·) ⁻¹' sv := by
      ext z; simp [sv, nvmTransform, mul_comm]
    have hmap := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v)
    have hvnn : NNReal.mk ((Real.sqrt v) ^ 2) (sq_nonneg _) * 1 = v.toNNReal := by
      ext; simp [Real.sq_sqrt hv.le, Real.coe_toNNReal v hv.le]
    rw [mul_zero, hvnn] at hmap
    rw [hpre, ← Measure.map_apply (by fun_prop) hsv, hmap,
      ProbabilityTheory.gaussianReal_apply 0 (by simp [hv]) sv, ← lintegral_indicator hsv,
      ← lintegral_const_mul _ ((ProbabilityTheory.measurable_gaussianPDF 0 v.toNNReal).indicator
        hsv)]
    refine lintegral_congr fun u ↦ ?_
    by_cases huv : (u, v) ∈ s
    · have hu_sv : u ∈ sv := huv
      simp only [indicator_of_mem hu_sv, indicator_of_mem huv, g, hv, ↓reduceIte,
        ProbabilityTheory.gaussianPDF_def, ← ENNReal.ofReal_mul (hfW_nn v)]
      congr 1
      have hsqpos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
      rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow, mul_comm u (Real.sqrt v)⁻¹,
        ProbabilityTheory.gaussianPDFReal_inv_mul hsqpos.ne' u, abs_of_pos hsqpos, mul_zero, hvnn]
      field_simp [hsqpos.ne']
    · have hu_sv : u ∉ sv := huv; simp [indicator_of_notMem hu_sv, indicator_of_notMem huv]

private theorem rpow_neg_half_mul_exp_le {u v : ℝ} (hu : u ≠ 0) (hv : 0 < v) :
    v ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * v)) ≤ |u|⁻¹ := by
  have h1 : u ^ 2 / v ≤ Real.exp (u ^ 2 / v) := by linarith [Real.add_one_le_exp (u ^ 2 / v)]
  have h2 : Real.sqrt (u ^ 2 / v) ≤ Real.sqrt (Real.exp (u ^ 2 / v)) := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_div (sq_nonneg u), Real.sqrt_sq_eq_abs, ← Real.exp_half,
    show u ^ 2 / v / 2 = u ^ 2 / (2 * v) by ring] at h2
  have hexp : Real.exp (-u ^ 2 / (2 * v)) ≤ Real.sqrt v / |u| := by
    rw [neg_div, Real.exp_neg]
    simpa [inv_div] using inv_anti₀ (div_pos (abs_pos.mpr hu) (Real.sqrt_pos.mpr hv)) h2
  rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq
    (by field_simp [(Real.sqrt_pos.mpr hv).ne', (abs_pos.mpr hu).ne'])

/-- **Probability density of `Z √W`** (`nvmMeasure 0 1 νW`) when `νW` has Lebesgue density `fW`
vanishing on `(-∞, 0]`. -/
theorem nvmMeasure_zero_one_eq_withDensity {νW : Measure ℝ} [IsProbabilityMeasure νW]
    {fW : ℝ → ℝ} (hfW_meas : Measurable fW) (hfW_nn : ∀ v, 0 ≤ fW v)
    (hfW_zero : ∀ v ≤ 0, fW v = 0)
    (hνW : νW = volume.withDensity (fun v ↦ ENNReal.ofReal (fW v))) :
    nvmMeasure 0 1 νW =
      volume.withDensity (fun u ↦ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * v)) * fW v)) := by
  have hνW_Iic : νW (Iic 0) = 0 := by
    rw [hνW, withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iic fun v hv ↦ by
        rw [hfW_zero v hv, ENNReal.ofReal_zero], lintegral_zero]
  have hae_pos : ∀ᵐ v ∂νW, 0 < v := by
    rw [ae_iff]; simpa only [not_lt, ← Iic_def] using hνW_Iic
  have hfW_int : Integrable fW :=
    TauCeti.Probability.integrable_of_eq_withDensity hνW hfW_meas.aemeasurable (.of_forall hfW_nn)
  have hmeas_pdf : Measurable fun p : ℝ × ℝ ↦
      ProbabilityTheory.gaussianPDF 0 (Real.toNNReal p.1) p.2 :=
    ProbabilityTheory.measurable_uncurry_gaussianPDF.comp
      (measurable_const.prodMk ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        measurable_snd))
  have h1 : nvmMeasure 0 1 νW = volume.withDensity
      (fun u ↦ ∫⁻ v, ProbabilityTheory.gaussianPDF 0 (Real.toNNReal v) u ∂νW) := by
    ext s hs
    rw [nvmMeasure_eq_bind 0 1 (measure_mono_null Iio_subset_Iic_self hνW_Iic)]
    simp only [one_pow, one_mul]
    have hmk : Measurable fun w : ℝ ↦ ProbabilityTheory.gaussianReal 0 w.toNNReal :=
      ProbabilityTheory.measurable_gaussianReal.comp
        (measurable_const.prodMk continuous_real_toNNReal.measurable)
    rw [Measure.bind_apply hs hmk.aemeasurable, withDensity_apply _ hs,
      lintegral_congr_ae (hae_pos.mono fun v hv ↦
        ProbabilityTheory.gaussianReal_apply 0 (by simp [hv]) s)]
    exact lintegral_lintegral_swap hmeas_pdf.aemeasurable
  rw [h1]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu
  have h_Ioi : (∫⁻ v, ProbabilityTheory.gaussianPDF 0 (Real.toNNReal v) u ∂νW) =
      ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ *
        (v ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * v)) * fW v)) := by
    have hmu : Measurable fun v : ℝ ↦ ProbabilityTheory.gaussianPDF 0 v.toNNReal u :=
      hmeas_pdf.comp (measurable_id.prodMk measurable_const)
    rw [hνW, lintegral_withDensity_eq_lintegral_mul _ hfW_meas.ennreal_ofReal hmu]
    simp only [Pi.mul_apply]
    have hcompl : ∫⁻ v in Iic (0 : ℝ), ENNReal.ofReal (fW v) *
        ProbabilityTheory.gaussianPDF 0 (Real.toNNReal v) u = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iic fun v hv ↦ by
        rw [hfW_zero v hv, ENNReal.ofReal_zero, zero_mul], lintegral_zero]
    rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi, hcompl, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    rw [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, Real.coe_toNNReal v hv.le]
    rw [← ENNReal.ofReal_mul (hfW_nn v)]
    congr 1
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv,
      show (Real.sqrt v)⁻¹ = v ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow],
      neg_div]; ring
  have hint : IntegrableOn
      (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * v)) * fW v) (Ioi 0) := by
    refine (hfW_int.integrableOn.const_mul |u|⁻¹).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hfW_nn v))]
    exact mul_le_mul_of_nonneg_right (rpow_neg_half_mul_exp_le hu hv) (hfW_nn v)
  rw [h_Ioi, ← ofReal_integral_eq_lintegral_ofReal
    (hint.const_mul (Real.sqrt (2 * Real.pi))⁻¹)
    ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (hfW_nn v))),
    integral_const_mul]

/-! ### GIG normalizing integral, boundary reductions, and Bessel-$K_a$ identities -/

/-- Normalizing integral `C(a, b, c) = ∫ x in Ioi 0, x ^ (a - 1) * exp (-(b * x + c / x) / 2)`. -/
def gigIntegral (a b c : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), x ^ (a - 1) * Real.exp (-(b * x + c / x) / 2)

theorem gigIntegral_def (a b c : ℝ) :
    gigIntegral a b c = ∫ x in Ioi (0 : ℝ), x ^ (a - 1) * Real.exp (-(b * x + c / x) / 2) := by rfl

theorem gigIntegral_eq_integral_gigKernel (a b c : ℝ) :
    gigIntegral a b c = ∫ x in Ioi (0 : ℝ), ProbabilityTheory.gigKernel a b c x :=
  setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦
    (ProbabilityTheory.gigKernel_of_pos a b c hx).symm

theorem gigIntegral_eq_gigNormConst (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    gigIntegral a b c = ProbabilityTheory.gigNormConst a b c := by
  rw [gigIntegral_eq_integral_gigKernel, ProbabilityTheory.integral_gigKernel_Ioi a hb hc]

theorem gigIntegral_pos (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : 0 < gigIntegral a b c := by
  rw [gigIntegral_eq_gigNormConst a hb hc]; exact ProbabilityTheory.gigNormConst_pos a hb hc

/-- **Three-branch integrability characterization** of the GIG integrand on `(0, ∞)`. -/
theorem integrableOn_gigIntegrand_Ioi_iff (a b c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-(b * x + c / x) / 2)) (Ioi 0) ↔
      (a = 0 ∧ 0 < b ∧ 0 < c) ∨ (0 < a ∧ 0 < b ∧ 0 ≤ c) ∨ (a < 0 ∧ 0 ≤ b ∧ 0 < c) := by
  rw [integrableOn_congr_fun (fun _ hx ↦ (ProbabilityTheory.gigKernel_of_pos a b c hx).symm)
    measurableSet_Ioi, ProbabilityTheory.integrableOn_gigKernel_Ioi_iff]
  constructor
  · rintro (⟨hb, hc⟩ | ⟨rfl, hc, ha⟩ | ⟨hb, rfl, ha⟩)
    · rcases lt_trichotomy a 0 with ha | rfl | ha
      · exact Or.inr (Or.inr ⟨ha, hb.le, hc⟩)
      · exact Or.inl ⟨rfl, hb, hc⟩
      · exact Or.inr (Or.inl ⟨ha, hb, hc.le⟩)
    · exact Or.inr (Or.inr ⟨ha, le_rfl, hc⟩)
    · exact Or.inr (Or.inl ⟨ha, hb, le_rfl⟩)
  · rintro (⟨rfl, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
    · exact Or.inl ⟨hb, hc⟩
    · rcases hc.eq_or_lt with rfl | hc'
      · exact Or.inr (Or.inr ⟨hb, rfl, ha⟩)
      · exact Or.inl ⟨hb, hc'⟩
    · rcases hb.eq_or_lt with rfl | hb'
      · exact Or.inr (Or.inl ⟨rfl, hc, ha⟩)
      · exact Or.inl ⟨hb', hc⟩

/-- Gamma boundary reduction (`c = 0`): `gigIntegral a b 0 = (b / 2) ^ (-a) * Γ(a)`. -/
theorem gigIntegral_zero_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gigIntegral a b 0 = (b / 2) ^ (-a) * Real.Gamma a := by
  have hb2 : 0 < b / 2 := half_pos hb
  have hcongr : EqOn (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-(b * x + 0 / x) / 2))
      (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-(b / 2 * x))) (Ioi 0) :=
    fun _ _ ↦ by dsimp only; congr 2; ring
  rw [gigIntegral_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb2, one_div, Real.inv_rpow hb2.le,
    Real.rpow_neg hb2.le, mul_comm]

/-- Normalizing the `c = 0` GIG boundary kernel on `(0, ∞)` recovers `gammaMeasure a (b / 2)`. -/
theorem withDensity_gigBoundary_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume.withDensity (fun x ↦ if 0 < x then
      ENNReal.ofReal (x ^ (a - 1) * Real.exp (-(b * x) / 2) / gigIntegral a b 0) else 0) =
      ProbabilityTheory.gammaMeasure a (b / 2) := by
  have hb2 : 0 < b / 2 := half_pos hb
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    ← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; by_cases hx : 0 < x
  · rw [ite_eq_left hx, indicator_of_mem hx, ProbabilityTheory.gammaPDF_of_nonneg hx.le,
      gigIntegral_zero_right ha hb]
    congr 1; rw [Real.rpow_neg hb2.le, show -(b / 2 * x) = -(b * x) / 2 by ring]
    field_simp [(Real.rpow_pos_of_pos hb2 a).ne', (Real.Gamma_pos_of_pos ha).ne']
  · rw [ite_eq_right hx, indicator_of_notMem hx]

/-- Inverse-Gamma boundary normalizing integral
`D(a, c) = ∫ x in Ioi 0, x ^ (-(a + 1)) * exp (-c / (2 * x))`. -/
def invGammaIntegral (a c : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), x ^ (-(a + 1)) * Real.exp (-c / (2 * x))

theorem invGammaIntegral_def (a c : ℝ) :
    invGammaIntegral a c = ∫ x in Ioi (0 : ℝ), x ^ (-(a + 1)) * Real.exp (-c / (2 * x)) := by rfl

theorem invGammaIntegral_eq_gigIntegral (a c : ℝ) :
    invGammaIntegral a c = gigIntegral (-a) 0 c := by
  rw [invGammaIntegral_def, gigIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by congr 2 <;> ring

/-- Exact evaluation: for `0 < a` and `0 < c`, `invGammaIntegral a c = (c / 2) ^ (-a) * Γ(a)`. -/
theorem invGammaIntegral_eq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    invGammaIntegral a c = (c / 2) ^ (-a) * Real.Gamma a := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hcongr : EqOn (fun x : ℝ ↦ x ^ (-(a + 1)) * Real.exp (-c / (2 * x)))
      (ProbabilityTheory.giwDiagPowerExpKernel (-(a + 1)) (c / 2)) (Ioi 0) := fun x hx ↦ by
    dsimp only; rw [ProbabilityTheory.giwDiagPowerExpKernel_of_pos _ _ hx]; congr 2; ring
  rw [invGammaIntegral_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
    ProbabilityTheory.integral_giwDiagPowerExpKernel_Ioi (by linarith) hc2,
    show - -(a + 1) - 1 = a by ring, Real.rpow_neg hc2.le, div_eq_inv_mul]

/-- Repaired unit-scale inverse-Gamma integral:
`∫ x in Ioi 0, x ^ (-(a + 1)) * exp (-1 / x) = Γ(a)`. -/
theorem integral_rpow_neg_add_one_exp_neg_inv {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ (-(a + 1)) * Real.exp (-1 / x) = Real.Gamma a := by
  have h := invGammaIntegral_eq ha two_pos
  rw [invGammaIntegral_def, div_self two_ne_zero, Real.one_rpow, one_mul] at h
  rw [← h]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by congr 2; ring

/-- Normalizing the `b = 0` inverse-Gamma boundary kernel recovers `inverseGammaMeasure a (c / 2)`.
-/
theorem withDensity_invGammaBoundary_eq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    volume.withDensity (fun x ↦ if 0 < x then
      ENNReal.ofReal (x ^ (-(a + 1)) * Real.exp (-c / (2 * x)) / invGammaIntegral a c) else 0) =
      TauCeti.Probability.inverseGammaMeasure a (c / 2) := by
  have hc2 : 0 < c / 2 := half_pos hc
  rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rcases le_or_gt x 0 with hx | hx
  · rw [ite_eq_right (not_lt.mpr hx), TauCeti.Probability.inverseGammaPDF_of_nonpos hx]
  · rw [ite_eq_left hx, TauCeti.Probability.inverseGammaPDF_of_pos ha hc2 hx,
      invGammaIntegral_eq ha hc]
    congr 1; rw [Real.rpow_neg hc2.le, show -a - 1 = -(a + 1) by ring,
      show -(c / 2) / x = -c / (2 * x) by ring]
    field_simp [(Real.rpow_pos_of_pos hc2 a).ne', (Real.Gamma_pos_of_pos ha).ne']

/-- Whenever `0 < a`, `0 < c`, and `c ≠ 2`, `(c / 2) ^ (-a) * invGammaIntegral a c` disagrees with
`invGammaIntegral a c`. -/
theorem invGammaIntegral_ne_paper_line250_of_ne_two {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hc2 : c ≠ 2) : (c / 2) ^ (-a) * invGammaIntegral a c ≠ invGammaIntegral a c := by
  have hpos : 0 < invGammaIntegral a c := by
    rw [invGammaIntegral_eq ha hc]
    exact mul_pos (Real.rpow_pos_of_pos (half_pos hc) _) (Real.Gamma_pos_of_pos ha)
  intro heq
  have h1 : (c / 2) ^ (-a) = 1 := mul_right_cancel₀ hpos.ne' (heq.trans (one_mul _).symm)
  rcases lt_or_gt_of_ne (show c / 2 ≠ 1 by intro h; apply hc2; linarith) with hlt | hgt
  · linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg (half_pos hc) hlt (neg_neg_of_pos ha)]
  · linarith [Real.rpow_lt_one_of_one_lt_of_neg hgt (neg_neg_of_pos ha)]

/-- Concrete counterexample at `a = 1, c = 4` to repeating `e^{-c / (2 x)}` inside the Gamma
factor of the inverse-Gamma normalizing constant. -/
theorem invGammaIntegral_ne_paper_line250 :
    ((4 : ℝ) / 2) ^ (-(1 : ℝ)) * invGammaIntegral 1 4 ≠ invGammaIntegral 1 4 :=
  invGammaIntegral_ne_paper_line250_of_ne_two one_pos (by norm_num) (by norm_num)

private theorem rpow_mul_rpow_eq_div_rpow (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    b ^ a * (b * c) ^ (-a / 2) = (b / c) ^ (a / 2) := by
  have hb2 : b ^ a = (b ^ 2) ^ (a / 2) := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb.le]; congr 1; norm_num; ring
  have hbc : (b * c) ^ (-a / 2) = ((b * c)⁻¹) ^ (a / 2) := by
    rw [show -a / 2 = -(a / 2) by ring, Real.rpow_neg (mul_pos hb hc).le,
      Real.inv_rpow (mul_pos hb hc).le]
  rw [hb2, hbc, ← Real.mul_rpow (sq_nonneg b) (inv_nonneg.mpr (mul_pos hb hc).le)]
  congr 1; field_simp [hb.ne', hc.ne']

private theorem div_rpow_mul_swap_eq_one (q : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (b / c) ^ q * (c / b) ^ q = 1 := by
  rw [← Real.mul_rpow (div_pos hb hc).le (div_pos hc hb).le, div_mul_div_cancel₀ hc.ne',
    div_self hb.ne', Real.one_rpow]

/-- Sharp reciprocal Bessel-$K_a$ formula in `(b / c) ^ (a / 2)` form for `0 < b` and `0 < c`. -/
theorem inv_gigIntegral_eq_div_besselK (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (gigIntegral a b c)⁻¹ = (b / c) ^ (a / 2) / (2 * Real.besselK a (Real.sqrt (b * c))) := by
  have hK : 0 < Real.besselK a (Real.sqrt (b * c)) :=
    Real.besselK_pos a (Real.sqrt_pos.mpr (mul_pos hb hc))
  rw [gigIntegral_eq_gigNormConst a hb hc, ProbabilityTheory.gigNormConst_def]
  refine inv_eq_of_mul_eq_one_left ?_
  calc (b / c) ^ (a / 2) / (2 * Real.besselK a (Real.sqrt (b * c))) *
        (2 * (c / b) ^ (a / 2) * Real.besselK a (Real.sqrt (b * c)))
      = ((b / c) ^ (a / 2) * (c / b) ^ (a / 2)) *
          ((2 * Real.besselK a (Real.sqrt (b * c))) /
            (2 * Real.besselK a (Real.sqrt (b * c)))) := by ring
    _ = 1 := by
          rw [div_rpow_mul_swap_eq_one (a / 2) hb hc,
            div_self (mul_ne_zero two_ne_zero hK.ne'), mul_one]

/-- Sharp repaired Bessel-$K_a$ formula for `(gigIntegral a b c)⁻¹` (`0 < b`, `0 < c`). -/
theorem inv_gigIntegral_eq_besselK (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (gigIntegral a b c)⁻¹ =
      b ^ a * (b * c) ^ (-a / 2) / (2 * Real.besselK a (Real.sqrt (b * c))) := by
  rw [rpow_mul_rpow_eq_div_rpow a hb hc, inv_gigIntegral_eq_div_besselK a hb hc]

/-- Sharp repaired Bessel-$K_a$ integral identity (`0 < b`, `0 < c`). -/
theorem besselK_eq_mul_gigIntegral (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Real.besselK a (Real.sqrt (b * c)) =
      c ^ (-a) * (b * c) ^ (a / 2) / 2 * gigIntegral a b c := by
  have hrel : c ^ (-a) * (b * c) ^ (a / 2) = (b / c) ^ (a / 2) := by
    have h := rpow_mul_rpow_eq_div_rpow (-a) hc hb
    rw [mul_comm c b, show - -a / 2 = a / 2 by ring, show -a / 2 = -(a / 2) by ring,
      Real.rpow_neg (div_pos hc hb).le, ← Real.inv_rpow (div_pos hc hb).le, inv_div] at h
    exact h
  rw [hrel, gigIntegral_eq_gigNormConst a hb hc, ProbabilityTheory.gigNormConst_def]
  calc Real.besselK a (Real.sqrt (b * c))
      = ((b / c) ^ (a / 2) * (c / b) ^ (a / 2)) * Real.besselK a (Real.sqrt (b * c)) := by
          rw [div_rpow_mul_swap_eq_one (a / 2) hb hc, one_mul]
    _ = (b / c) ^ (a / 2) / 2 * (2 * (c / b) ^ (a / 2) * Real.besselK a (Real.sqrt (b * c))) := by
          ring

/-- Counterexample showing that for `a ≠ 0`, `0 < b`, `0 < c` with `b ≠ c`, inverting the exponents
to `b ^ (-a) * (b * c) ^ (a / 2)` disagrees with `(gigIntegral a b c)⁻¹`. -/
theorem inv_gigIntegral_ne_paper_line202 {a b c : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) :
    (gigIntegral a b c)⁻¹ ≠
      b ^ (-a) * (b * c) ^ (a / 2) / (2 * Real.besselK a (Real.sqrt (b * c))) := by
  rw [inv_gigIntegral_eq_div_besselK a hb hc]
  have hrhs : b ^ (-a) * (b * c) ^ (a / 2) = (c / b) ^ (a / 2) := by
    have h := rpow_mul_rpow_eq_div_rpow (-a) hb hc
    rw [show - -a / 2 = a / 2 by ring, show -a / 2 = -(a / 2) by ring,
      Real.rpow_neg (div_pos hb hc).le, ← Real.inv_rpow (div_pos hb hc).le, inv_div] at h
    exact h
  rw [hrhs]
  have hK : 2 * Real.besselK a (Real.sqrt (b * c)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.besselK_pos a (Real.sqrt_pos.mpr (mul_pos hb hc))).ne'
  intro heq
  have hp : (b / c) ^ (a / 2) = (c / b) ^ (a / 2) := (div_left_inj₀ hK).mp heq
  have hsq : (b / c) ^ a = 1 := by
    have hmul := congrArg (· * (b / c) ^ (a / 2)) hp
    rw [← Real.rpow_add (div_pos hb hc), add_halves, mul_comm ((c / b) ^ (a / 2)),
      div_rpow_mul_swap_eq_one (a / 2) hb hc] at hmul
    exact hmul
  rcases lt_or_gt_of_ne (show b / c ≠ 1 from fun h ↦ hbc ((div_eq_one_iff_eq hc.ne').mp h))
    with hlt | hgt <;> rcases lt_or_gt_of_ne ha with han | hap
  · linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg (div_pos hb hc) hlt han]
  · linarith [Real.rpow_lt_one (div_pos hb hc).le hlt hap]
  · linarith [Real.rpow_lt_one_of_one_lt_of_neg hgt han]
  · linarith [Real.one_lt_rpow hgt hap]

/-- Concrete specialization of `inv_gigIntegral_ne_paper_line202` at `a = 1 / 2, b = 1, c = 4`. -/
theorem inv_gigIntegral_ne_paper_line202_witness :
    (gigIntegral (1 / 2) 1 4)⁻¹ ≠ (1 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 * 4 : ℝ) ^ ((1 / 2 : ℝ) / 2) /
      (2 * Real.besselK (1 / 2) (Real.sqrt (1 * 4))) :=
  inv_gigIntegral_ne_paper_line202 (by norm_num) one_pos (by norm_num) (by norm_num)

/-- Concrete counterexample at `a = 1 / 2, b = 1, c = 4` showing that `(b * c) ^ (a / b)` falsifies
the Bessel-$K_a$ identity. -/
theorem besselK_ne_paper_line209 :
    Real.besselK (1 / 2) (Real.sqrt (1 * 4)) ≠
      (4 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 * 4 : ℝ) ^ ((1 / 2 : ℝ) / 1) / 2 * gigIntegral (1 / 2) 1 4 := by
  rw [besselK_eq_mul_gigIntegral (1 / 2) one_pos (by norm_num : (0 : ℝ) < 4)]
  have hg : 0 < gigIntegral (1 / 2) 1 4 := gigIntegral_pos (1 / 2) one_pos (by norm_num)
  have hlt : (4 : ℝ) ^ ((1 / 2 : ℝ) / 2) < (4 : ℝ) ^ ((1 / 2 : ℝ) / 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hc : 0 < (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  simp only [one_mul]; intro heq; nlinarith [mul_right_cancel₀ hg.ne' heq]

/-! ### Generalized hyperbolic laws and Lebesgue densities -/

/-- Gamma generalized hyperbolic law `gamma-gh(a, b, 0, μ, σ)` (`0 < a`, `0 < b`, `0 < σ`),
totalized to `0` outside the valid parameter domain. -/
def gammaGHMeasure (a b μ σ : ℝ) : Measure ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < σ then nvmMeasure μ σ (ProbabilityTheory.gammaMeasure a b) else 0

theorem gammaGHMeasure_def (a b μ σ : ℝ) :
    gammaGHMeasure a b μ σ =
      if 0 < a ∧ 0 < b ∧ 0 < σ then nvmMeasure μ σ (ProbabilityTheory.gammaMeasure a b)
      else 0 := by rfl

theorem gammaGHMeasure_of_pos {a b : ℝ} (μ : ℝ) {σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    gammaGHMeasure a b μ σ = nvmMeasure μ σ (ProbabilityTheory.gammaMeasure a b) :=
  ite_eq_left ⟨ha, hb, hσ⟩

@[simp]
theorem gammaGHMeasure_of_not_pos {a b : ℝ} (μ : ℝ) {σ : ℝ} (h : ¬ (0 < a ∧ 0 < b ∧ 0 < σ)) :
    gammaGHMeasure a b μ σ = 0 := ite_eq_right h

theorem isProbabilityMeasure_gammaGHMeasure {a b : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    IsProbabilityMeasure (gammaGHMeasure a b μ σ) := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hb
  rw [gammaGHMeasure_of_pos μ ha hb hσ]; infer_instance

@[simp]
theorem isProbabilityMeasure_gammaGHMeasure_iff (a b μ σ : ℝ) :
    IsProbabilityMeasure (gammaGHMeasure a b μ σ) ↔ 0 < a ∧ 0 < b ∧ 0 < σ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hσ⟩ ↦ isProbabilityMeasure_gammaGHMeasure μ ha hb hσ⟩
  by_contra hp; have hu := h.measure_univ; rw [gammaGHMeasure_of_not_pos μ hp] at hu; simp at hu

/-- Inverse-Gamma generalized hyperbolic law `ig-gh` (`0 < a`, `0 < β`, `0 < σ`), totalized to `0`
outside the valid parameter domain. -/
def igGHMeasure (a β μ σ : ℝ) : Measure ℝ :=
  if 0 < a ∧ 0 < β ∧ 0 < σ then nvmMeasure μ σ (TauCeti.Probability.inverseGammaMeasure a β) else 0

theorem igGHMeasure_def (a β μ σ : ℝ) :
    igGHMeasure a β μ σ =
      if 0 < a ∧ 0 < β ∧ 0 < σ then nvmMeasure μ σ (TauCeti.Probability.inverseGammaMeasure a β)
      else 0 := by rfl

theorem igGHMeasure_of_pos {a β : ℝ} (μ : ℝ) {σ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    igGHMeasure a β μ σ = nvmMeasure μ σ (TauCeti.Probability.inverseGammaMeasure a β) :=
  ite_eq_left ⟨ha, hβ, hσ⟩

@[simp]
theorem igGHMeasure_of_not_pos {a β : ℝ} (μ : ℝ) {σ : ℝ} (h : ¬ (0 < a ∧ 0 < β ∧ 0 < σ)) :
    igGHMeasure a β μ σ = 0 := ite_eq_right h

theorem isProbabilityMeasure_igGHMeasure {a β : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) : IsProbabilityMeasure (igGHMeasure a β μ σ) := by
  let := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure ha hβ
  rw [igGHMeasure_of_pos μ ha hβ hσ]; infer_instance

@[simp]
theorem isProbabilityMeasure_igGHMeasure_iff (a β μ σ : ℝ) :
    IsProbabilityMeasure (igGHMeasure a β μ σ) ↔ 0 < a ∧ 0 < β ∧ 0 < σ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hβ, hσ⟩ ↦ isProbabilityMeasure_igGHMeasure μ ha hβ hσ⟩
  by_contra hp; have hu := h.measure_univ; rw [igGHMeasure_of_not_pos μ hp] at hu; simp at hu

/-- Generalized inverse Gaussian generalized hyperbolic law `gig-gh(a, b, c, μ, σ)` (`0 < b`,
`0 < c`, `0 < σ`), totalized to `0` outside the valid parameter domain. -/
def gigGHMeasure (a b c μ σ : ℝ) : Measure ℝ :=
  if 0 < b ∧ 0 < c ∧ 0 < σ then nvmMeasure μ σ (ProbabilityTheory.gigMeasure a b c) else 0

theorem gigGHMeasure_def (a b c μ σ : ℝ) :
    gigGHMeasure a b c μ σ =
      if 0 < b ∧ 0 < c ∧ 0 < σ then nvmMeasure μ σ (ProbabilityTheory.gigMeasure a b c)
      else 0 := by rfl

theorem gigGHMeasure_of_pos (a : ℝ) {b c : ℝ} (μ : ℝ) {σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hσ : 0 < σ) :
    gigGHMeasure a b c μ σ = nvmMeasure μ σ (ProbabilityTheory.gigMeasure a b c) :=
  ite_eq_left ⟨hb, hc, hσ⟩

@[simp]
theorem gigGHMeasure_of_not_pos (a : ℝ) {b c : ℝ} (μ : ℝ) {σ : ℝ}
    (h : ¬ (0 < b ∧ 0 < c ∧ 0 < σ)) : gigGHMeasure a b c μ σ = 0 := ite_eq_right h

theorem isProbabilityMeasure_gigGHMeasure (a : ℝ) {b c : ℝ} (μ : ℝ) {σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hσ : 0 < σ) : IsProbabilityMeasure (gigGHMeasure a b c μ σ) := by
  let := ProbabilityTheory.isProbabilityMeasure_gigMeasure a hb hc
  rw [gigGHMeasure_of_pos a μ hb hc hσ]; infer_instance

@[simp]
theorem isProbabilityMeasure_gigGHMeasure_iff (a b c μ σ : ℝ) :
    IsProbabilityMeasure (gigGHMeasure a b c μ σ) ↔ 0 < b ∧ 0 < c ∧ 0 < σ := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, hc, hσ⟩ ↦ isProbabilityMeasure_gigGHMeasure a μ hb hc hσ⟩
  by_contra hp; have hu := h.measure_univ; rw [gigGHMeasure_of_not_pos a μ hp] at hu; simp at hu

private theorem map_add_mul_withDensity (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (g x)).map (fun x : ℝ ↦ μ + σ * x) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (σ⁻¹ * g (σ⁻¹ * (u - μ)))) := by
  rw [TauCeti.Probability.map_affine_withDensity_volume _ hσ.ne']
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp [TauCeti.Probability.affineDensity_apply, abs_of_pos hσ,
    ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le), div_eq_inv_mul]

/-- Unit-scale Gamma-NVM density (`0 < a`, `0 < β`). -/
theorem nvmMeasure_zero_one_gammaMeasure_eq_withDensity {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    nvmMeasure 0 1 (ProbabilityTheory.gammaMeasure a β) =
      volume.withDensity (fun u ↦ ENNReal.ofReal
        (β ^ a / (Real.sqrt (2 * Real.pi) * Real.Gamma a) *
          gigIntegral (a - 1 / 2) (2 * β) (u ^ 2))) := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hβ
  let fW : ℝ → ℝ := fun v ↦
    if 0 < v then β ^ a / Real.Gamma a * v ^ (a - 1) * Real.exp (-(β * v)) else 0
  have hfW_meas : Measurable fW :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
  have hfW_nn : ∀ v, 0 ≤ fW v := fun v ↦ by
    dsimp only [fW]; split_ifs with hv
    · exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hβ.le a)
        (Real.Gamma_pos_of_pos ha).le) (Real.rpow_nonneg hv.le _)) (Real.exp_pos _).le
    · exact le_rfl
  have hνW : ProbabilityTheory.gammaMeasure a β =
      volume.withDensity (fun v ↦ ENNReal.ofReal (fW v)) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      ← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only [fW]; by_cases hv : 0 < v
    · rw [indicator_of_mem hv, ProbabilityTheory.gammaPDF_of_nonneg hv.le, ite_eq_left hv]
    · rw [indicator_of_notMem hv, ite_eq_right hv, ENNReal.ofReal_zero]
  rw [nvmMeasure_zero_one_eq_withDensity hfW_meas hfW_nn
    (fun v hv ↦ ite_eq_right (not_lt.mpr hv)) hνW]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; congr 1
  have hcongr : EqOn (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * v)) * fW v)
      (fun v : ℝ ↦ (β ^ a / Real.Gamma a) *
        (v ^ (a - 1 / 2 - 1) * Real.exp (-(2 * β * v + u ^ 2 / v) / 2))) (Ioi 0) :=
    fun v (hv : 0 < v) ↦ by
      dsimp only [fW]; rw [ite_eq_left hv]
      have hp : v ^ (-(1 / 2 : ℝ)) * v ^ (a - 1) = v ^ (a - 1 / 2 - 1) := by
        rw [← Real.rpow_add hv]; congr 1; ring
      have he : Real.exp (-u ^ 2 / (2 * v)) * Real.exp (-(β * v)) =
          Real.exp (-(2 * β * v + u ^ 2 / v) / 2) := by rw [← Real.exp_add]; congr 1; ring
      rw [← hp, ← he]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← gigIntegral_def]; ring

/-- **Lebesgue density of `gammaGHMeasure`** for `0 < a`, `0 < β`, `0 < σ`, and `μ : ℝ`. -/
theorem gammaGHMeasure_eq_withDensity {a β : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    gammaGHMeasure a β μ σ =
      volume.withDensity (fun u ↦ ENNReal.ofReal
        (β ^ a / (σ * Real.sqrt (2 * Real.pi) * Real.Gamma a) *
          gigIntegral (a - 1 / 2) (2 * β) (σ⁻¹ ^ 2 * (u - μ) ^ 2))) := by
  rw [gammaGHMeasure_of_pos μ ha hβ hσ, nvmMeasure_eq_map,
    nvmMeasure_zero_one_gammaMeasure_eq_withDensity ha hβ, map_add_mul_withDensity μ hσ]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; congr 1; rw [mul_pow]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne',
    (Real.Gamma_pos_of_pos ha).ne']

/-- Unit-scale repaired inverse-Gamma NVM density (`0 < a`, `0 < β`). -/
theorem nvmMeasure_zero_one_inverseGammaMeasure_eq_withDensity {a β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) :
    nvmMeasure 0 1 (TauCeti.Probability.inverseGammaMeasure a β) =
      volume.withDensity (fun u ↦ ENNReal.ofReal
        (2 ^ (a + 1 / 2) * β ^ a * Real.Gamma (a + 1 / 2) /
          (Real.Gamma a * Real.sqrt (2 * Real.pi)) *
          (u ^ 2 + 2 * β) ^ (-(a + 1 / 2)))) := by
  let := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure ha hβ
  have hνW : TauCeti.Probability.inverseGammaMeasure a β =
      volume.withDensity (fun v ↦ ENNReal.ofReal
        (TauCeti.Probability.inverseGammaPDFReal a β v)) := by
    rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
    congr 1; ext v; exact TauCeti.Probability.inverseGammaPDF_eq_ofReal a β v
  rw [nvmMeasure_zero_one_eq_withDensity
    (TauCeti.Probability.measurable_inverseGammaPDFReal a β)
    (TauCeti.Probability.inverseGammaPDFReal_nonneg a β)
    (fun v hv ↦ TauCeti.Probability.inverseGammaPDFReal_of_nonpos hv a β) hνW]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; congr 1
  have hcongr : EqOn (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * v)) *
        TauCeti.Probability.inverseGammaPDFReal a β v)
      (fun v : ℝ ↦ (β ^ a / Real.Gamma a) *
        (v ^ (-(a + 1 / 2 + 1)) * Real.exp (-(u ^ 2 + 2 * β) / (2 * v)))) (Ioi 0) :=
    fun v (hv : 0 < v) ↦ by
      dsimp only; rw [TauCeti.Probability.inverseGammaPDFReal_of_pos ha hβ hv]
      have hp : v ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) = v ^ (-(a + 1 / 2 + 1)) := by
        rw [← Real.rpow_add hv]; congr 1; ring
      have he : Real.exp (-u ^ 2 / (2 * v)) * Real.exp (-β / v) =
          Real.exp (-(u ^ 2 + 2 * β) / (2 * v)) := by
        rw [← Real.exp_add]; congr 1; field_simp [hv.ne']; ring
      rw [← hp, ← he]; ring
  have huβ : 0 < u ^ 2 + 2 * β := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← invGammaIntegral_def,
    invGammaIntegral_eq (by linarith : 0 < a + 1 / 2) huβ]
  have hdiv : ((u ^ 2 + 2 * β) / 2) ^ (-(a + 1 / 2)) =
      2 ^ (a + 1 / 2) * (u ^ 2 + 2 * β) ^ (-(a + 1 / 2)) := by
    rw [div_eq_mul_inv, Real.mul_rpow huβ.le (by positivity),
      Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
  rw [hdiv]
  field_simp [(Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne',
    (Real.Gamma_pos_of_pos ha).ne']

/-- **Lebesgue density of `igGHMeasure`** for `0 < a`, `0 < β`, `0 < σ`, and `μ : ℝ`. -/
theorem igGHMeasure_eq_withDensity {a β : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    igGHMeasure a β μ σ =
      volume.withDensity (fun u ↦ ENNReal.ofReal
        (2 ^ (a + 1 / 2) * β ^ a * Real.Gamma (a + 1 / 2) /
          (σ * Real.Gamma a * Real.sqrt (2 * Real.pi)) *
          (σ⁻¹ ^ 2 * (u - μ) ^ 2 + 2 * β) ^ (-(a + 1 / 2)))) := by
  rw [igGHMeasure_of_pos μ ha hβ hσ, nvmMeasure_eq_map,
    nvmMeasure_zero_one_inverseGammaMeasure_eq_withDensity ha hβ, map_add_mul_withDensity μ hσ]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; congr 1; rw [mul_pow]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne',
    (Real.Gamma_pos_of_pos ha).ne']

/-- Counterexample showing that `(u ^ (-2) + 2 * β) ^ (-(a + 1 / 2))` is not Lebesgue integrable on
`ℝ` for any `0 < a` and `0 < β`. -/
theorem not_integrable_paper_line293 {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    ¬ Integrable (fun u : ℝ ↦ 2 ^ (a + 1 / 2) * β ^ a * Real.Gamma (a + 1 / 2) /
      (Real.Gamma a * Real.sqrt (2 * Real.pi)) * (u ^ (-2 : ℝ) + 2 * β) ^ (-(a + 1 / 2))) := by
  intro hint
  set C : ℝ := 2 ^ (a + 1 / 2) * β ^ a * Real.Gamma (a + 1 / 2) /
    (Real.Gamma a * Real.sqrt (2 * Real.pi))
  have hC : 0 < C := by
    dsimp only [C]
    have hΓ1 : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hΓ2 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    positivity
  set m : ℝ := C * (1 + 2 * β) ^ (-(a + 1 / 2))
  have hm : 0 < m := mul_pos hC (Real.rpow_pos_of_pos (by positivity) _)
  have hconst : IntegrableOn (fun _ : ℝ ↦ m) (Ioi (1 : ℝ)) := by
    refine hint.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hle1 : u ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu.le (by norm_num)
    have hbase : 0 < u ^ (-2 : ℝ) + 2 * β := by positivity
    have hrpow : (1 + 2 * β) ^ (-(a + 1 / 2)) ≤ (u ^ (-2 : ℝ) + 2 * β) ^ (-(a + 1 / 2)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hbase.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hbase _)
        (Real.rpow_le_rpow hbase.le (by linarith) (by linarith))
    rw [Real.norm_of_nonneg hm.le]; exact mul_le_mul_of_nonneg_left hrpow hC.le
  have hfin : volume (Ioi (1 : ℝ)) < ⊤ :=
    ((integrableOn_const_iff (C := m)).mp hconst).resolve_left (by simp [hm.ne'])
  simp at hfin

/-- Concrete value discrepancy at `a = 1, β = 1 / 2, u = 2` between `(u^2 + 2β)^{-(a + 1/2)}` and
`(u^{-2} + 2β)^{-(a + 1/2)}`. -/
theorem igZSqrtW_density_ne_paper_line293 :
    2 ^ ((1 : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (1 : ℝ) * Real.Gamma (1 + 1 / 2) /
        (Real.Gamma 1 * Real.sqrt (2 * Real.pi)) *
        ((2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ)) ^ (-((1 : ℝ) + 1 / 2)) ≠
      2 ^ ((1 : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (1 : ℝ) * Real.Gamma (1 + 1 / 2) /
        (Real.Gamma 1 * Real.sqrt (2 * Real.pi)) *
        ((2 : ℝ) ^ (-2 : ℝ) + 2 * (1 / 2 : ℝ)) ^ (-((1 : ℝ) + 1 / 2)) := by
  have hC : 0 < 2 ^ ((1 : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (1 : ℝ) * Real.Gamma (1 + 1 / 2) /
      (Real.Gamma 1 * Real.sqrt (2 * Real.pi)) := by
    have hΓ : 0 < Real.Gamma (1 + 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hlt : ((2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ)) ^ (-((1 : ℝ) + 1 / 2)) <
      ((2 : ℝ) ^ (-2 : ℝ) + 2 * (1 / 2 : ℝ)) ^ (-((1 : ℝ) + 1 / 2)) := by
    have hbase : (2 : ℝ) ^ (-2 : ℝ) + 2 * (1 / 2 : ℝ) < (2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) := by
      have : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
          Real.rpow_natCast]; norm_num
      linarith
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_lt_rpow (by positivity) hbase (by norm_num))
  exact fun heq ↦ by linarith [mul_left_cancel₀ hC.ne' heq]

/-- Unit-scale repaired GIG-NVM density (`a : ℝ`, `0 < b`, `0 < c`). -/
theorem nvmMeasure_zero_one_gigMeasure_eq_withDensity (a : ℝ) {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) :
    nvmMeasure 0 1 (ProbabilityTheory.gigMeasure a b c) =
      volume.withDensity (fun u ↦ ENNReal.ofReal
        (1 / (gigIntegral a b c * Real.sqrt (2 * Real.pi)) *
          gigIntegral (a - 1 / 2) b (c + u ^ 2))) := by
  let := ProbabilityTheory.isProbabilityMeasure_gigMeasure a hb hc
  rw [nvmMeasure_zero_one_eq_withDensity (ProbabilityTheory.measurable_gigPDFReal a b c)
    (ProbabilityTheory.gigPDFReal_nonneg a b c)
    (fun v hv ↦ ProbabilityTheory.gigPDFReal_of_nonpos a b c hv)
    (ProbabilityTheory.gigMeasure_eq_withDensity a b c)]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; congr 1
  have hcongr : EqOn (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * v)) *
        ProbabilityTheory.gigPDFReal a b c v)
      (fun v : ℝ ↦ (gigIntegral a b c)⁻¹ *
        (v ^ (a - 1 / 2 - 1) * Real.exp (-(b * v + (c + u ^ 2) / v) / 2))) (Ioi 0) :=
    fun v (hv : 0 < v) ↦ by
      dsimp only
      rw [ProbabilityTheory.gigPDFReal_of_pos a hb hc hv, ← gigIntegral_eq_gigNormConst a hb hc]
      have hp : v ^ (-(1 / 2 : ℝ)) * v ^ (a - 1) = v ^ (a - 1 / 2 - 1) := by
        rw [← Real.rpow_add hv]; congr 1; ring
      have he : Real.exp (-u ^ 2 / (2 * v)) * Real.exp (-(b * v + c / v) / 2) =
          Real.exp (-(b * v + (c + u ^ 2) / v) / 2) := by
        rw [← Real.exp_add]; congr 1; field_simp [hv.ne']; ring
      rw [← hp, ← he]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← gigIntegral_def]
  field_simp [(gigIntegral_pos a hb hc).ne', (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']

/-- **Lebesgue density of `gigGHMeasure`** for `a : ℝ`, `0 < b`, `0 < c`, `0 < σ`, and `μ : ℝ`. -/
theorem gigGHMeasure_eq_withDensity (a : ℝ) {b c : ℝ} (μ : ℝ) {σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hσ : 0 < σ) :
    gigGHMeasure a b c μ σ =
      volume.withDensity (fun u ↦ ENNReal.ofReal
        (1 / (σ * gigIntegral a b c * Real.sqrt (2 * Real.pi)) *
          gigIntegral (a - 1 / 2) b (c + σ⁻¹ ^ 2 * (u - μ) ^ 2))) := by
  rw [gigGHMeasure_of_pos a μ hb hc hσ, nvmMeasure_eq_map,
    nvmMeasure_zero_one_gigMeasure_eq_withDensity a hb hc, map_add_mul_withDensity μ hσ]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; congr 1; rw [mul_pow]
  field_simp [hσ.ne', (gigIntegral_pos a hb hc).ne',
    (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']

/-- Including `σ` in the denominator of the unscaled (`σ = 1`) GIG-NVM density makes its total
Lebesgue integral over `ℝ` equal `σ⁻¹` instead of `1`. -/
theorem integral_paper_line297_eq_inv_sigma (a : ℝ) {b c : ℝ} (σ : ℝ) (hb : 0 < b) (hc : 0 < c) :
    (∫ u : ℝ, 1 / (σ * gigIntegral a b c * Real.sqrt (2 * Real.pi)) *
      gigIntegral (a - 1 / 2) b (c + u ^ 2)) = σ⁻¹ := by
  let := ProbabilityTheory.isProbabilityMeasure_gigMeasure a hb hc
  let g : ℝ → ℝ := fun u ↦ 1 / (gigIntegral a b c * Real.sqrt (2 * Real.pi)) *
    gigIntegral (a - 1 / 2) b (c + u ^ 2)
  have hF : Measurable (uncurry fun u v : ℝ ↦
      ProbabilityTheory.gigKernel (a - 1 / 2) b (c + u ^ 2) v) :=
    ProbabilityTheory.measurable_uncurry_gigKernel.comp
      ((measurable_const.prodMk (measurable_const.prodMk
        (by fun_prop : Measurable fun p : ℝ × ℝ ↦ c + p.1 ^ 2))).prodMk measurable_snd)
  have hg_meas : Measurable g := by
    dsimp only [g]; simp_rw [gigIntegral_eq_integral_gigKernel]
    exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right.measurable
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦
    mul_nonneg (div_nonneg zero_le_one (mul_nonneg (gigIntegral_pos a hb hc).le
      (Real.sqrt_nonneg _))) (gigIntegral_pos (a - 1 / 2) hb (by positivity)).le
  have hwd := nvmMeasure_zero_one_gigMeasure_eq_withDensity a hb hc
  have hone : ∫ u : ℝ, g u = 1 := by
    have h1 := TauCeti.Probability.integral_withDensity_ofReal (μ := volume)
      hg_meas.aemeasurable (.of_forall hg_nn) (fun _ ↦ (1 : ℝ))
    rw [← hwd] at h1; simpa using h1.symm
  have hfactor : (fun u : ℝ ↦ 1 / (σ * gigIntegral a b c * Real.sqrt (2 * Real.pi)) *
      gigIntegral (a - 1 / 2) b (c + u ^ 2)) = fun u ↦ σ⁻¹ * g u := by ext u; dsimp only [g]; ring
  rw [hfactor, integral_const_mul, hone, mul_one]

/-- Concrete counterexample at `σ = 2, a = 1, b = 1, c = 1`: dividing the unit-scale `Z √W` GIG
density by `σ` integrates over `ℝ` to `1 / 2 ≠ 1`. -/
theorem integral_paper_line297_witness_ne_one :
    (∫ u : ℝ, 1 / ((2 : ℝ) * gigIntegral 1 1 1 * Real.sqrt (2 * Real.pi)) *
      gigIntegral (1 - 1 / 2) 1 (1 + u ^ 2)) = 1 / 2 ∧ (1 / 2 : ℝ) ≠ 1 :=
  ⟨by simpa [one_div] using integral_paper_line297_eq_inv_sigma 1 2 one_pos one_pos, by norm_num⟩

/-! ### Characteristic functions, Laplace transforms, and infinite divisibility of GHD laws -/

/-- **Characteristic function of a normal variance mixture** when `νW((-∞, 0)) = 0`. -/
theorem charFun_nvmMeasure (μ σ : ℝ) {νW : Measure ℝ} [IsProbabilityMeasure νW]
    (hνW : νW (Iio 0) = 0) (t : ℝ) :
    charFun (nvmMeasure μ σ νW) t =
      Complex.exp (Complex.I * μ * t) * (laplaceTransform νW (σ ^ 2 * t ^ 2 / 2) : ℂ) := by
  have _ : IsProbabilityMeasure
      (νW.bind fun w ↦ ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2 * w))) := by
    rw [← nvmMeasure_eq_bind μ σ hνW]; infer_instance
  rw [nvmMeasure_eq_bind μ σ hνW,
    Measure.charFun_bind νW (measurable_gaussianReal_kernel μ σ).aemeasurable]
  have hcongr : (fun w : ℝ ↦
      charFun (ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2 * w))) t) =ᵐ[νW]
      fun w ↦ Complex.exp (Complex.I * μ * t) *
        (Real.exp (-(σ ^ 2 * t ^ 2 / 2) * w) : ℂ) := by
    filter_upwards [ae_nonneg_of_Iio_zero_eq_zero hνW] with w hw
    rw [charFun_gaussianReal_eq, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hw),
      sub_eq_add_neg, Complex.exp_add, Complex.ofReal_exp]
    congr 2; push_cast; ring
  rw [integral_congr_ae hcongr, integral_const_mul, integral_complex_ofReal, laplaceTransform_def]

/-- Laplace transform of `gammaMeasure a β` (`0 < a`, `0 < β`, `0 ≤ t`). -/
theorem laplaceTransform_gammaMeasure {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    laplaceTransform (ProbabilityTheory.gammaMeasure a β) t = (1 + t / β) ^ (-a) := by
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure ha hβ (t := -t) (by linarith)
  simpa [laplaceTransform_def, ProbabilityTheory.mgf, sub_eq_add_neg, neg_div] using hmgf

/-- Laplace transform of `inverseGammaMeasure a β` (`0 < a`, `0 < β`). -/
theorem laplaceTransform_inverseGammaMeasure {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (t : ℝ) :
    laplaceTransform (TauCeti.Probability.inverseGammaMeasure a β) t =
      β ^ a / Real.Gamma a * gigIntegral (-a) (2 * t) (2 * β) := by
  rw [laplaceTransform_def, TauCeti.Probability.inverseGammaMeasure_eq_withDensity,
    funext (TauCeti.Probability.inverseGammaPDF_eq_ofReal a β),
    TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_inverseGammaPDFReal a β).aemeasurable
      (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg a β)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun x hx ↦ by
      simp [TauCeti.Probability.inverseGammaPDFReal_of_nonpos (not_lt.mp hx)]]
  have hcongr : EqOn (fun x : ℝ ↦ TauCeti.Probability.inverseGammaPDFReal a β x •
        Real.exp (-t * x))
      (fun x : ℝ ↦ (β ^ a / Real.Gamma a) *
        (x ^ (-a - 1) * Real.exp (-((2 * t) * x + (2 * β) / x) / 2))) (Ioi 0) :=
    fun x (hx : 0 < x) ↦ by
      dsimp only
      have he : Real.exp (-β / x) * Real.exp (-t * x) =
          Real.exp (-((2 * t) * x + (2 * β) / x) / 2) := by
        rw [← Real.exp_add]; congr 1; field_simp [hx.ne']; ring
      rw [smul_eq_mul, TauCeti.Probability.inverseGammaPDFReal_of_pos ha hβ hx, ← he]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← gigIntegral_def]

/-- Laplace transform of `gigMeasure a b c` (`0 < b`, `0 < c`). -/
theorem laplaceTransform_gigMeasure (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    laplaceTransform (ProbabilityTheory.gigMeasure a b c) t =
      gigIntegral a (b + 2 * t) c / gigIntegral a b c := by
  rw [laplaceTransform_def, ProbabilityTheory.integral_gigMeasure_eq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun x hx ↦ by
      simp [ProbabilityTheory.gigPDFReal_of_nonpos a b c (not_lt.mp hx)]]
  have hcongr : EqOn (fun x : ℝ ↦ ProbabilityTheory.gigPDFReal a b c x • Real.exp (-t * x))
      (fun x : ℝ ↦ (x ^ (a - 1) * Real.exp (-((b + 2 * t) * x + c / x) / 2)) /
        gigIntegral a b c) (Ioi 0) :=
    fun x (hx : 0 < x) ↦ by
      dsimp only
      rw [smul_eq_mul, ProbabilityTheory.gigPDFReal_of_pos a hb hc hx,
        ← gigIntegral_eq_gigNormConst a hb hc, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
      congr 2; congr 1; field_simp [hx.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_div, ← gigIntegral_def]

/-- Characteristic function of `igGHMeasure a β μ σ` for `0 < a`, `0 < β`, `0 < σ`. -/
theorem charFun_igGHMeasure {a β : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) (t : ℝ) :
    charFun (igGHMeasure a β μ σ) t = Complex.exp (Complex.I * μ * t) *
      ((β ^ a / Real.Gamma a * gigIntegral (-a) (σ ^ 2 * t ^ 2) (2 * β) : ℝ) : ℂ) := by
  let := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure ha hβ
  have h0 : TauCeti.Probability.inverseGammaMeasure a β (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (TauCeti.Probability.inverseGammaMeasure_Iic_zero a β)
  rw [igGHMeasure_of_pos μ ha hβ hσ, charFun_nvmMeasure μ σ h0 t,
    laplaceTransform_inverseGammaMeasure ha hβ, show 2 * (σ ^ 2 * t ^ 2 / 2) = σ ^ 2 * t ^ 2 by
      ring]

/-- Characteristic function of `gigGHMeasure a b c μ σ` for `0 < b`, `0 < c`, `0 < σ`. -/
theorem charFun_gigGHMeasure (a : ℝ) {b c : ℝ} (μ : ℝ) {σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hσ : 0 < σ) (t : ℝ) :
    charFun (gigGHMeasure a b c μ σ) t = Complex.exp (Complex.I * μ * t) *
      ((gigIntegral a (b + σ ^ 2 * t ^ 2) c / gigIntegral a b c : ℝ) : ℂ) := by
  let := ProbabilityTheory.isProbabilityMeasure_gigMeasure a hb hc
  have h0 : ProbabilityTheory.gigMeasure a b c (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (ProbabilityTheory.gigMeasure_Iic_zero a b c)
  rw [gigGHMeasure_of_pos a μ hb hc hσ, charFun_nvmMeasure μ σ h0 t,
    laplaceTransform_gigMeasure a hb hc, show b + 2 * (σ ^ 2 * t ^ 2 / 2) = b + σ ^ 2 * t ^ 2 by
      ring]

/-- Explicit `k`-th convolution root of `nvmMeasure μ σ νW` induced by a `k`-th convolution root
`ρ` of the mixing law `νW` (`νW((-∞, 0)) = 0`, `1 ≤ k`). -/
theorem convolutionPower_nvmMeasure_div (μ σ : ℝ) {νW ρ : Measure ℝ}
    [IsProbabilityMeasure νW] [IsProbabilityMeasure ρ] (hν0 : νW (Iio 0) = 0)
    {k : ℕ} (hk : 1 ≤ k) (hroot : ρ.convolutionPower k = νW) :
    (nvmMeasure (μ / k) σ ρ).convolutionPower k = nvmMeasure μ σ νW ∧
      ∀ t : ℝ, charFun (nvmMeasure (μ / k) σ ρ) t =
        Complex.exp (Complex.I * (μ / k : ℝ) * t) *
          ((laplaceTransform νW (σ ^ 2 * t ^ 2 / 2) ^ (1 / (k : ℝ)) : ℝ) : ℂ) := by
  have hρ0 : ρ (Iio 0) = 0 := convolutionRoot_Iio_zero_eq_zero hν0 hk hroot
  have hpi : (Measure.pi fun _ : Fin k ↦ ρ).map (fun x : Fin k → ℝ ↦ ∑ i, x i) = νW := by
    rw [← hroot]; refine Measure.ext_of_charFun <| funext fun u ↦ ?_
    rw [Measure.charFun_convolutionPower, charFun_apply_real,
      integral_map (by fun_prop) (by fun_prop)]
    simp only [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
    simpa [charFun_apply_real] using
      integral_fintype_prod_eq_pow (ι := Fin k) (fun x : ℝ ↦ Complex.exp (↑u * ↑x * Complex.I))
  have hlap (s : ℝ) : laplaceTransform νW s = (laplaceTransform ρ s) ^ k := by
    rw [← hpi, laplaceTransform_def, integral_map (by fun_prop) (by fun_prop)]
    simp only [Finset.mul_sum, Real.exp_sum]
    simpa [laplaceTransform_def] using
      integral_fintype_prod_eq_pow (ι := Fin k) (fun x : ℝ ↦ Real.exp (-s * x))
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨Measure.ext_of_charFun <| funext fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [Measure.charFun_convolutionPower, charFun_nvmMeasure (μ / k) σ hρ0 t,
      charFun_nvmMeasure μ σ hν0 t, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
      ← hlap (σ ^ 2 * t ^ 2 / 2)]
    congr 2; simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hkC]
  · have hnn : 0 ≤ laplaceTransform ρ (σ ^ 2 * t ^ 2 / 2) := by
      rw [laplaceTransform_def]; exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
    rw [charFun_nvmMeasure (μ / k) σ hρ0 t, hlap (σ ^ 2 * t ^ 2 / 2),
      ← Real.rpow_natCast (laplaceTransform ρ _) k, ← Real.rpow_mul hnn, mul_one_div_cancel hk0,
      Real.rpow_one]

/-- **Infinite divisibility transfer to normal variance mixtures** (`νW((-∞, 0)) = 0`). -/
theorem isInfinitelyDivisible_nvmMeasure (μ σ : ℝ) {νW : Measure ℝ}
    (hν0 : νW (Iio 0) = 0) (hν : ProbabilityTheory.IsInfinitelyDivisible νW) :
    ProbabilityTheory.IsInfinitelyDivisible (nvmMeasure μ σ νW) := by
  let := hν.isProbabilityMeasure
  rw [ProbabilityTheory.isInfinitelyDivisible_iff]; refine ⟨inferInstance, fun k hk ↦ ?_⟩
  obtain ⟨ρ, hρ, hroot⟩ := hν.exists_root hk
  exact ⟨nvmMeasure (μ / k) σ ρ, inferInstance,
    (convolutionPower_nvmMeasure_div μ σ hν0 hk hroot).1⟩

private theorem gammaMeasure_Iio_zero (a β : ℝ) :
    ProbabilityTheory.gammaMeasure a β (Iio 0) = 0 := by
  have hae := TauCeti.Probability.ae_pos_gammaMeasure a β
  rw [ae_iff] at hae; exact measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx)) hae

/-- **Characteristic function of `gammaGHMeasure`** (`0 < a`, `0 < β`, `0 < σ`). -/
theorem charFun_gammaGHMeasure {a β : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) (t : ℝ) :
    charFun (gammaGHMeasure a β μ σ) t = Complex.exp (Complex.I * μ * t) *
      ((1 + σ ^ 2 * t ^ 2 / (2 * β) : ℝ) : ℂ) ^ (-(a : ℂ)) := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hβ
  rw [gammaGHMeasure_of_pos μ ha hβ hσ, charFun_nvmMeasure μ σ (gammaMeasure_Iio_zero a β) t,
    laplaceTransform_gammaMeasure ha hβ (by positivity),
    show (σ ^ 2 * t ^ 2 / 2) / β = σ ^ 2 * t ^ 2 / (2 * β) by ring,
    Complex.ofReal_cpow (by positivity : 0 ≤ 1 + σ ^ 2 * t ^ 2 / (2 * β)), Complex.ofReal_neg]

/-- **Convolution additivity of `gammaGHMeasure`** in `(a, μ)` at fixed `(β, σ)`. -/
theorem gammaGHMeasure_conv_gammaGHMeasure {a₁ a₂ β : ℝ} (μ₁ μ₂ : ℝ) {σ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hβ : 0 < β) (hσ : 0 < σ) :
    gammaGHMeasure a₁ β μ₁ σ ∗ gammaGHMeasure a₂ β μ₂ σ =
      gammaGHMeasure (a₁ + a₂) β (μ₁ + μ₂) σ := by
  let := isProbabilityMeasure_gammaGHMeasure μ₁ ha₁ hβ hσ
  let := isProbabilityMeasure_gammaGHMeasure μ₂ ha₂ hβ hσ
  let := isProbabilityMeasure_gammaGHMeasure (μ₁ + μ₂) (add_pos ha₁ ha₂) hβ hσ
  refine Measure.ext_of_charFun <| funext fun t ↦ ?_
  set B : ℝ := 1 + σ ^ 2 * t ^ 2 / (2 * β)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hc (a : ℝ) : (B : ℂ) ^ (-(a : ℂ)) = ((B ^ (-a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hB.le, Complex.ofReal_neg]
  rw [charFun_conv, charFun_gammaGHMeasure μ₁ ha₁ hβ hσ t, charFun_gammaGHMeasure μ₂ ha₂ hβ hσ t,
    charFun_gammaGHMeasure (μ₁ + μ₂) (add_pos ha₁ ha₂) hβ hσ t, hc a₁, hc a₂, hc (a₁ + a₂)]
  have hrpow : B ^ (-a₁) * B ^ (-a₂) = B ^ (-(a₁ + a₂)) := by rw [← Real.rpow_add hB, neg_add]
  calc Complex.exp (Complex.I * ↑μ₁ * ↑t) * ↑(B ^ (-a₁)) *
        (Complex.exp (Complex.I * ↑μ₂ * ↑t) * ↑(B ^ (-a₂)))
      = (Complex.exp (Complex.I * ↑μ₁ * ↑t) * Complex.exp (Complex.I * ↑μ₂ * ↑t)) *
          ((B ^ (-a₁) * B ^ (-a₂) : ℝ) : ℂ) := by push_cast; ring
    _ = Complex.exp (Complex.I * ↑(μ₁ + μ₂) * ↑t) * ↑(B ^ (-(a₁ + a₂))) := by
          rw [← Complex.exp_add, hrpow]; congr 2; push_cast; ring

private theorem convolutionPower_gammaGHMeasure {a β : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    ∀ k : ℕ, 1 ≤ k →
      (gammaGHMeasure a β μ σ).convolutionPower k = gammaGHMeasure (k * a) β (k * μ) σ
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    let := isProbabilityMeasure_gammaGHMeasure μ ha hβ hσ
    rw [Nat.cast_one, one_mul, one_mul, Measure.convolutionPower_one]
  | k + 2, _ => by
    have ih := convolutionPower_gammaGHMeasure μ ha hβ hσ (k + 1) (by omega)
    have hka : 0 < ((k + 1 : ℕ) : ℝ) * a := mul_pos (Nat.cast_pos.mpr (by omega)) ha
    rw [Measure.convolutionPower_succ, ih,
      gammaGHMeasure_conv_gammaGHMeasure _ _ hka ha hβ hσ]
    congr 1 <;> (push_cast; ring)

/-- Explicit `n`-th convolution root of `gammaGHMeasure a β μ σ` (`n ≥ 1`). -/
theorem convolutionPower_gammaGHMeasure_div {a β : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    (gammaGHMeasure (a / n) β (μ / n) σ).convolutionPower n = gammaGHMeasure a β μ σ := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [convolutionPower_gammaGHMeasure (μ / n) (div_pos ha hnpos) hβ hσ n hn,
    mul_div_cancel₀ _ hnpos.ne', mul_div_cancel₀ _ hnpos.ne']

/-- **Infinite divisibility of `gammaGHMeasure`** (`0 < a`, `0 < β`, `0 < σ`). -/
theorem isInfinitelyDivisible_gammaGHMeasure {a β : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    ProbabilityTheory.IsInfinitelyDivisible (gammaGHMeasure a β μ σ) := by
  rw [gammaGHMeasure_of_pos μ ha hβ hσ]
  have hgamma : ProbabilityTheory.gammaMeasure a β = shiftedGammaMeasure 0 a β := by
    simp [shiftedGammaMeasure_def]
  refine isInfinitelyDivisible_nvmMeasure μ σ (gammaMeasure_Iio_zero a β) ?_
  rw [hgamma]; exact isInfinitelyDivisible_shiftedGammaMeasure 0 ha hβ

/-- Translation of `gammaGHMeasure` by adding a constant shifts `μ`. -/
theorem gammaGHMeasure_map_add_const (a b μ σ c : ℝ) :
    (gammaGHMeasure a b μ σ).map (fun x : ℝ ↦ x + c) = gammaGHMeasure a b (μ + c) σ := by
  by_cases h : 0 < a ∧ 0 < b ∧ 0 < σ
  · rw [gammaGHMeasure_of_pos μ h.1 h.2.1 h.2.2, gammaGHMeasure_of_pos (μ + c) h.1 h.2.1 h.2.2,
      nvmMeasure_map_add_const]
  · rw [gammaGHMeasure_of_not_pos μ h, gammaGHMeasure_of_not_pos (μ + c) h, Measure.map_zero]

/-- Centering/translation of `gammaGHMeasure` by subtracting a constant shifts `μ`. -/
theorem gammaGHMeasure_map_sub_const (a b μ σ c : ℝ) :
    (gammaGHMeasure a b μ σ).map (fun x : ℝ ↦ x - c) = gammaGHMeasure a b (μ - c) σ := by
  simpa [sub_eq_add_neg] using gammaGHMeasure_map_add_const a b μ σ (-c)

/-! ### Exact moments of `gammaGHMeasure` for variation and quadratic-variation analysis -/

private theorem integrable_pow_four_gammaGHMeasure_zero (a β σ : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ 4) (gammaGHMeasure a β 0 σ) := by
  by_cases h : 0 < a ∧ 0 < β ∧ 0 < σ
  · obtain ⟨ha, hβ, hσ⟩ := h
    let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hβ
    rw [gammaGHMeasure_of_pos 0 ha hβ hσ, nvmMeasure_def,
      integrable_map_measure (by fun_prop) (by fun_prop)]
    have hZ : Integrable (fun z : ℝ ↦ σ ^ 4 * z ^ 4) (ProbabilityTheory.gaussianReal 0 1) := by
      have h4 := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow
        (by norm_num)
      refine (h4.congr (ae_of_all _ fun z ↦ ?_)).const_mul (σ ^ 4)
      dsimp only [id_eq]; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul,
        sq_abs]
    have hW : Integrable (fun w : ℝ ↦ (Real.sqrt w) ^ 4) (ProbabilityTheory.gammaMeasure a β) :=
      (TauCeti.Probability.integrable_pow_gammaMeasure ha hβ 2).congr
        ((TauCeti.Probability.ae_pos_gammaMeasure a β).mono fun w hw ↦ by
          dsimp only; rw [show (Real.sqrt w) ^ 4 = ((Real.sqrt w) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hw.le])
    exact (hZ.mul_prod hW).congr (ae_of_all _ fun p ↦ by dsimp only [Function.comp_def]; ring)
  · rw [gammaGHMeasure_of_not_pos 0 h]; exact integrable_zero_measure

/-- The identity random variable belongs to `L^4(gammaGHMeasure a β μ σ)` for all parameters. -/
theorem memLp_id_gammaGHMeasure_four (a β μ σ : ℝ) :
    MemLp (id : ℝ → ℝ) 4 (gammaGHMeasure a β μ σ) := by
  by_cases h : 0 < a ∧ 0 < β ∧ 0 < σ
  · obtain ⟨ha, hβ, hσ⟩ := h
    let := isProbabilityMeasure_gammaGHMeasure 0 ha hβ hσ
    have h0 : MemLp (id : ℝ → ℝ) 4 (gammaGHMeasure a β 0 σ) := by
      rw [← integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by norm_num)]
      refine (integrable_pow_four_gammaGHMeasure_zero a β σ).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [id_eq]
      rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hmap : gammaGHMeasure a β μ σ = (gammaGHMeasure a β 0 σ).map (fun x : ℝ ↦ μ + 1 * x) := by
      simpa [add_comm] using (gammaGHMeasure_map_add_const a β 0 σ μ).symm
    rw [hmap, TauCeti.Probability.memLp_id_map_affine_iff one_ne_zero]; exact h0
  · rw [gammaGHMeasure_of_not_pos μ h]; exact memLp_measure_zero

/-- The identity random variable belongs to `L^2(gammaGHMeasure a β μ σ)` for all parameters. -/
theorem memLp_id_gammaGHMeasure_two (a β μ σ : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (gammaGHMeasure a β μ σ) := by
  by_cases h : 0 < a ∧ 0 < β ∧ 0 < σ
  · let := isProbabilityMeasure_gammaGHMeasure μ h.1 h.2.1 h.2.2
    exact (memLp_id_gammaGHMeasure_four a β μ σ).mono_exponent (by norm_num)
  · rw [gammaGHMeasure_of_not_pos μ h]; exact memLp_measure_zero

/-- `x ↦ |x|` is integrable under `gammaGHMeasure a β μ σ` for all parameters. -/
theorem integrable_abs_gammaGHMeasure (a β μ σ : ℝ) :
    Integrable (fun x : ℝ ↦ |x|) (gammaGHMeasure a β μ σ) := by
  by_cases h : 0 < a ∧ 0 < β ∧ 0 < σ
  · let := isProbabilityMeasure_gammaGHMeasure μ h.1 h.2.1 h.2.2
    have h1 : MemLp (id : ℝ → ℝ) 1 (gammaGHMeasure a β μ σ) :=
      (memLp_id_gammaGHMeasure_four a β μ σ).mono_exponent (by norm_num)
    simpa using (memLp_one_iff_integrable.mp h1).norm
  · rw [gammaGHMeasure_of_not_pos μ h]; exact integrable_zero_measure

/-- `id` is integrable under `gammaGHMeasure a β μ σ` for all parameters. -/
theorem integrable_id_gammaGHMeasure (a β μ σ : ℝ) :
    Integrable (id : ℝ → ℝ) (gammaGHMeasure a β μ σ) := by
  by_cases h : 0 < a ∧ 0 < β ∧ 0 < σ
  · let := isProbabilityMeasure_gammaGHMeasure μ h.1 h.2.1 h.2.2
    exact memLp_one_iff_integrable.mp
      ((memLp_id_gammaGHMeasure_four a β μ σ).mono_exponent (by norm_num))
  · rw [gammaGHMeasure_of_not_pos μ h]; exact integrable_zero_measure

/-- **Mean of `gammaGHMeasure`**: `∫ x, x ∂gammaGHMeasure a β μ σ = μ`. -/
@[simp]
theorem integral_id_gammaGHMeasure {a β : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) : ∫ x, x ∂gammaGHMeasure a β μ σ = μ := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hβ
  let := isProbabilityMeasure_gammaGHMeasure 0 ha hβ hσ
  have h0 : ∫ x, x ∂gammaGHMeasure a β 0 σ = 0 := by
    rw [gammaGHMeasure_of_pos 0 ha hβ hσ, nvmMeasure_def,
      integral_map (f := fun x : ℝ ↦ x) (by fun_prop) (by fun_prop)]
    have hcongr : (fun p : ℝ × ℝ ↦ 0 + σ * p.1 * Real.sqrt p.2) =
        fun p : ℝ × ℝ ↦ (fun z ↦ σ * z) p.1 * Real.sqrt p.2 := by ext p; ring
    rw [hcongr, integral_prod_mul (fun z ↦ σ * z) Real.sqrt, integral_const_mul,
      ProbabilityTheory.integral_id_gaussianReal, mul_zero, zero_mul]
  have hmap : gammaGHMeasure a β μ σ = (gammaGHMeasure a β 0 σ).map (fun x : ℝ ↦ μ + 1 * x) := by
    simpa [add_comm] using (gammaGHMeasure_map_add_const a β 0 σ μ).symm
  rw [hmap, TauCeti.Probability.integral_id_map_affine (integrable_id_gammaGHMeasure a β 0 σ), h0]
  ring

/-- **First absolute moment of centered `gammaGHMeasure`**. -/
theorem integral_abs_gammaGHMeasure_zero {a β σ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    ∫ x, |x| ∂gammaGHMeasure a β 0 σ =
      σ * Real.sqrt (2 / (Real.pi * β)) * (Real.Gamma (a + 1 / 2) / Real.Gamma a) := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hβ
  rw [gammaGHMeasure_of_pos 0 ha hβ hσ, nvmMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have hcongr : (fun p : ℝ × ℝ ↦ |0 + σ * p.1 * Real.sqrt p.2|) =
      fun p : ℝ × ℝ ↦ (fun z ↦ σ * |z|) p.1 * Real.sqrt p.2 := by
    ext p; rw [zero_add, abs_mul, abs_mul, abs_of_pos hσ, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt_ae : (fun w : ℝ ↦ Real.sqrt w) =ᵐ[ProbabilityTheory.gammaMeasure a β]
      fun w ↦ w ^ (1 / 2 : ℝ) :=
    (TauCeti.Probability.ae_pos_gammaMeasure a β).mono fun w _ ↦ Real.sqrt_eq_rpow w
  rw [hcongr, integral_prod_mul (fun z ↦ σ * |z|) Real.sqrt, integral_const_mul,
    TauCeti.Probability.integral_abs_gaussianReal, NNReal.coe_one, mul_one,
    integral_congr_ae hsqrt_ae,
    TauCeti.Probability.integral_rpow_gammaMeasure ha hβ (q := 1 / 2) (by linarith)]
  have hβpow : β ^ (-(1 / 2 : ℝ)) = (Real.sqrt β)⁻¹ := by
    rw [Real.rpow_neg hβ.le, ← Real.sqrt_eq_rpow]
  have hrad : Real.sqrt (2 / Real.pi) * (Real.sqrt β)⁻¹ = Real.sqrt (2 / (Real.pi * β)) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hβ).ne']
  rw [hβpow, ← hrad]; ring

/-- **Second moment of centered `gammaGHMeasure`**: `∫ x, x ^ 2 ∂gammaGHMeasure a β 0 σ = σ^2 a/β`.
-/
theorem integral_sq_gammaGHMeasure_zero {a β σ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    ∫ x, x ^ 2 ∂gammaGHMeasure a β 0 σ = σ ^ 2 * (a / β) := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hβ
  rw [gammaGHMeasure_of_pos 0 ha hβ hσ, nvmMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have hcongr : (fun p : ℝ × ℝ ↦ (0 + σ * p.1 * Real.sqrt p.2) ^ 2) =
      fun p : ℝ × ℝ ↦ (fun z ↦ σ ^ 2 * z ^ 2) p.1 * (fun w ↦ (Real.sqrt w) ^ 2) p.2 := by
    ext p; ring
  have hsq_ae : (fun w : ℝ ↦ (Real.sqrt w) ^ 2) =ᵐ[ProbabilityTheory.gammaMeasure a β]
      fun w ↦ w :=
    (TauCeti.Probability.ae_pos_gammaMeasure a β).mono fun w hw ↦ Real.sq_sqrt hw.le
  rw [hcongr, integral_prod_mul (fun z ↦ σ ^ 2 * z ^ 2) (fun w ↦ (Real.sqrt w) ^ 2),
    integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one,
    zero_pow two_ne_zero, add_zero, mul_one, integral_congr_ae hsq_ae,
    TauCeti.Probability.integral_id_gammaMeasure ha hβ]

/-- **Fourth moment of centered `gammaGHMeasure`**. -/
theorem integral_pow_four_gammaGHMeasure_zero {a β σ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    ∫ x, x ^ 4 ∂gammaGHMeasure a β 0 σ = 3 * σ ^ 4 * (a * (a + 1) / β ^ 2) := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hβ
  rw [gammaGHMeasure_of_pos 0 ha hβ hσ, nvmMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have hcongr : (fun p : ℝ × ℝ ↦ (0 + σ * p.1 * Real.sqrt p.2) ^ 4) =
      fun p : ℝ × ℝ ↦ (fun z ↦ σ ^ 4 * z ^ 4) p.1 * (fun w ↦ (Real.sqrt w) ^ 4) p.2 := by
    ext p; ring
  have h4_ae : (fun w : ℝ ↦ (Real.sqrt w) ^ 4) =ᵐ[ProbabilityTheory.gammaMeasure a β]
      fun w ↦ w ^ 2 :=
    (TauCeti.Probability.ae_pos_gammaMeasure a β).mono fun w hw ↦ by
      dsimp only; rw [show (Real.sqrt w) ^ 4 = ((Real.sqrt w) ^ 2) ^ 2 by ring, Real.sq_sqrt hw.le]
  have hZ4 : ∫ z : ℝ, z ^ 4 ∂ProbabilityTheory.gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [hcongr, integral_prod_mul (fun z ↦ σ ^ 4 * z ^ 4) (fun w ↦ (Real.sqrt w) ^ 4),
    integral_const_mul, hZ4, integral_congr_ae h4_ae,
    TauCeti.Probability.integral_sq_gammaMeasure ha hβ]; ring

/-- **Variance of `gammaGHMeasure`**: `Var[id; gammaGHMeasure a β μ σ] = σ ^ 2 * (a / β)`. -/
theorem variance_id_gammaGHMeasure {a β : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    Var[id; gammaGHMeasure a β μ σ] = σ ^ 2 * (a / β) := by
  let := isProbabilityMeasure_gammaGHMeasure 0 ha hβ hσ
  have hmap : gammaGHMeasure a β μ σ = (gammaGHMeasure a β 0 σ).map (fun x : ℝ ↦ μ + 1 * x) := by
    simpa [add_comm] using (gammaGHMeasure_map_add_const a β 0 σ μ).symm
  rw [hmap, TauCeti.Probability.variance_id_map_affine, one_pow, one_mul,
    variance_eq_sub (memLp_id_gammaGHMeasure_two a β 0 σ)]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_sq_gammaGHMeasure_zero ha hβ hσ, integral_id_gammaGHMeasure 0 ha hβ hσ]; ring

/-- **Variance of `|X|` under centered `gammaGHMeasure`**. -/
theorem variance_abs_gammaGHMeasure_zero {a β σ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    Var[fun x : ℝ ↦ |x|; gammaGHMeasure a β 0 σ] = σ ^ 2 * (a / β) -
      (σ * Real.sqrt (2 / (Real.pi * β)) * (Real.Gamma (a + 1 / 2) / Real.Gamma a)) ^ 2 := by
  let := isProbabilityMeasure_gammaGHMeasure 0 ha hβ hσ
  change Var[|id|; gammaGHMeasure a β 0 σ] = _
  rw [variance_eq_sub (memLp_id_gammaGHMeasure_two a β 0 σ).abs]
  simp only [Pi.pow_apply, Pi.abs_apply, id_eq, sq_abs]
  rw [integral_sq_gammaGHMeasure_zero ha hβ hσ, integral_abs_gammaGHMeasure_zero ha hβ hσ]

/-- **Variance of `X ^ 2` under centered `gammaGHMeasure`**. -/
theorem variance_sq_gammaGHMeasure_zero {a β σ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hσ : 0 < σ) :
    Var[fun x : ℝ ↦ x ^ 2; gammaGHMeasure a β 0 σ] =
      2 * σ ^ 4 * a ^ 2 / β ^ 2 + 3 * σ ^ 4 * a / β ^ 2 := by
  let := isProbabilityMeasure_gammaGHMeasure 0 ha hβ hσ
  have hLp : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gammaGHMeasure a β 0 σ) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr <|
      (integrable_pow_four_gammaGHMeasure_zero a β σ).congr (ae_of_all _ fun x ↦ by ring)
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply]
  have h4 : (∫ x : ℝ, (x ^ 2) ^ 2 ∂gammaGHMeasure a β 0 σ) =
      ∫ x : ℝ, x ^ 4 ∂gammaGHMeasure a β 0 σ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [h4, integral_pow_four_gammaGHMeasure_zero ha hβ hσ,
    integral_sq_gammaGHMeasure_zero ha hβ hσ]
  field_simp [hβ.ne']; ring

end Papers.arxiv_2212_06268

end

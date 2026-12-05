module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FourierRestriction.SteinTomasConv
public import PaperLib.Analysis.Interpolation.SteinInterpolation
public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2204_11347.Defs
public import Papers.arxiv_2204_11347.FourierDecay
public import Papers.arxiv_2204_11347.GelfandShilovGaussian

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2204_11347.GelfandShilov
import Papers.arxiv_2204_11347.RestrictionNecessary
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Analytic Convolution Kernel and Strip Estimates for Restriction (Section 4)

This module constructs the Gaussian-damped analytic convolution kernel $K_\varepsilon(w, x)$ used
in the proof of Theorem 2 (`\ref{Restrict thm}`) of Godoy and Rocha (`arXiv:2204.11347`), together
with measure-preserving splitting $\mathbb{R}^4 \simeq \mathbb{R}^2 \times \mathbb{R}^2$,
weak continuity and holomorphicity on the strip $0 \le \mathrm{Re}(w) \le 1$, and exponential
boundary estimates on $\mathrm{Re}(w) = 0$ (via Theorem 1) and $\mathrm{Re}(w) = 1$ (via
$L^\infty$ Fourier bounds).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter Complex
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped Convolution ENNReal NNReal Topology InnerProductSpace SchwartzMap Real FourierTransform
open scoped ContDiff

/-! ### Measure-preserving splitting $\mathbb{R}^4 \simeq \mathbb{R}^2 \times \mathbb{R}^2$ and
    Gaussian helpers -/

private noncomputable def eR4Prod : R2 × R2 ≃ᵐ R4 :=
  (((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ)
        (finSumFinEquiv (m := 2) (n := 2))).trans
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)))

private lemma eR4Prod_apply (p : R2 × R2) : eR4Prod p = joinR2 p.1 p.2 := by
  ext i
  fin_cases i
  · change Equiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (finSumFinEquiv (m := 2) (n := 2))
      ((Equiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm
        (fun i ↦ p.1 i, fun j ↦ p.2 j))
      (finSumFinEquiv (m := 2) (n := 2) (Sum.inl 0)) = joinR2 p.1 p.2 0
    rw [Equiv.piCongrLeft_sumInl]
    simp
  · change Equiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (finSumFinEquiv (m := 2) (n := 2))
      ((Equiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm
        (fun i ↦ p.1 i, fun j ↦ p.2 j))
      (finSumFinEquiv (m := 2) (n := 2) (Sum.inl 1)) = joinR2 p.1 p.2 1
    rw [Equiv.piCongrLeft_sumInl]
    simp
  · change Equiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (finSumFinEquiv (m := 2) (n := 2))
      ((Equiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm
        (fun i ↦ p.1 i, fun j ↦ p.2 j))
      (finSumFinEquiv (m := 2) (n := 2) (Sum.inr 0)) = joinR2 p.1 p.2 2
    rw [Equiv.piCongrLeft_sumInr]
    simp
  · change Equiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (finSumFinEquiv (m := 2) (n := 2))
      ((Equiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm
        (fun i ↦ p.1 i, fun j ↦ p.2 j))
      (finSumFinEquiv (m := 2) (n := 2) (Sum.inr 1)) = joinR2 p.1 p.2 3
    rw [Equiv.piCongrLeft_sumInr]
    simp

private lemma volume_preserving_eR4Prod :
    MeasurePreserving eR4Prod (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm
  have h2 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)
      (volume.prod volume) (volume.prod volume) := h1.prod h1
  have h3 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  have h4 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (finSumFinEquiv (m := 2) (n := 2)))
      volume volume :=
    volume_measurePreserving_piCongrLeft _ _
  have h5 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  exact h5.comp (h4.comp (h3.comp h2))

theorem integral_R4_eq_prod {F : R4 → ℂ} :
    ∫ x : R4, F x = ∫ p : R2 × R2, F (joinR2 p.1 p.2) := by
  rw [← volume_preserving_eR4Prod.integral_comp eR4Prod.measurableEmbedding]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [eR4Prod_apply]

theorem integrable_R4_iff_prod {F : R4 → ℂ} :
    Integrable F volume ↔
      Integrable (fun p : R2 × R2 ↦ F (joinR2 p.1 p.2)) (volume.prod volume) := by
  have h := volume_preserving_eR4Prod.integrable_comp_emb eR4Prod.measurableEmbedding (g := F)
  simpa [Function.comp_def, eR4Prod_apply] using h.symm

theorem norm_sndR2_le (x : R4) : ‖sndR2 x‖ ≤ ‖x‖ := by
  have hsq : ‖sndR2 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    conv_rhs => rw [← joinR2_fstR2_sndR2 x, norm_sq_joinR2]
    nlinarith [sq_nonneg ‖fstR2 x‖]
  nlinarith [norm_nonneg (sndR2 x), norm_nonneg x]

theorem integrable_one_add_norm_cexp_neg_sq_R4 {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : R4 ↦ (1 + ‖x‖) * Real.exp (-(ε * ‖x‖ ^ 2))) volume := by
  let g : 𝓢(R4, ℂ) := SchwartzMap.gaussian (V := R4) (b := (ε : ℂ)) (by simpa using hε)
  have hg_norm : ∀ x : R4, ‖g x‖ = Real.exp (-(ε * ‖x‖ ^ 2)) := fun x ↦ by
    simp only [g, SchwartzMap.gaussian_apply, Complex.norm_exp, Complex.neg_re, neg_mul]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h0 : Integrable (fun x : R4 ↦ Real.exp (-(ε * ‖x‖ ^ 2))) volume :=
    (g.integrable (μ := volume)).norm.congr (Filter.Eventually.of_forall hg_norm)
  have h1 : Integrable (fun x : R4 ↦ ‖x‖ * Real.exp (-(ε * ‖x‖ ^ 2))) volume :=
    (g.integrable_pow_mul volume 1).congr (Filter.Eventually.of_forall fun x ↦ by
      simp [hg_norm])
  have heq : (fun x : R4 ↦ (1 + ‖x‖) * Real.exp (-(ε * ‖x‖ ^ 2))) =
      fun x : R4 ↦ Real.exp (-(ε * ‖x‖ ^ 2)) + ‖x‖ * Real.exp (-(ε * ‖x‖ ^ 2)) := by
    ext x; ring
  rw [heq]
  exact h0.add h1

theorem integrable_cexp_neg_mul_sq_R2 {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : R2 ↦ Real.exp (-(ε * ‖x‖ ^ 2))) volume := by
  let g : 𝓢(R2, ℂ) := SchwartzMap.gaussian (V := R2) (b := (ε : ℂ)) (by simpa using hε)
  exact (g.integrable (μ := volume)).norm.congr (Filter.Eventually.of_forall fun x ↦ by
    simp only [g, SchwartzMap.gaussian_apply, Complex.norm_exp, Complex.neg_re, neg_mul]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re])

theorem integral_cexp_neg_mul_sq_R2 {ε : ℝ} (hε : 0 < ε) (v : R2) :
    ∫ x : R2, Complex.exp (-((⟪x, v⟫_ℝ : ℂ) * Complex.I)) *
      Complex.exp (-((ε * ‖x‖ ^ 2 : ℝ) : ℂ)) =
      ((4 * π ^ 2 : ℝ) : ℂ) * gauss2D ε v := by
  have hft := fourierUnnorm_gaussian_R2 hε v
  rw [fourierUnnorm_apply] at hft
  rw [hft, gauss2D_def, ← mul_assoc]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero, hε.ne']

/-! ### Analytic convolution kernel $K_\varepsilon(w, x)$ and strip/boundary estimates -/

/-- Affine reparametrization mapping the interpolation strip $0 \le \mathrm{Re}\, w \le 1$
to the analytic-family strip $-a \le \mathrm{Re}\, z \le 2$ via $z = -a + (2 + a) w$. -/
noncomputable def stripMap (a_exp : ℝ) (w : ℂ) : ℂ :=
  -((a_exp : ℝ) : ℂ) + ((2 + a_exp : ℝ) : ℂ) * w

theorem stripMap_def (a_exp : ℝ) (w : ℂ) :
    stripMap a_exp w = -((a_exp : ℝ) : ℂ) + ((2 + a_exp : ℝ) : ℂ) * w := by
  rw [stripMap]

theorem stripMap_re_bounds {a_exp : ℝ} (_ha0 : 0 ≤ a_exp) (ha1 : a_exp ≤ 1 / 3)
    {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    -1 / 3 ≤ (2 - stripMap a_exp w).re ∧ (2 - stripMap a_exp w).re ≤ 7 / 3 := by
  have hre : (2 - stripMap a_exp w).re = 2 + a_exp - (2 + a_exp) * w.re := by
    simp only [stripMap_def, sub_re, re_ofNat, add_re, neg_re, ofReal_re, mul_re, ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [hre]
  have hw0 : 0 ≤ w.re := hw.1
  have hw1 : w.re ≤ 1 := hw.2
  have h2a : 0 ≤ 2 + a_exp := by linarith
  constructor
  · nlinarith
  · nlinarith

/-- Gaussian-regularized analytic convolution kernel $K_\varepsilon(w, x)$ on $\mathbb{R}^4$
used to interpolate the $L^p \to L^{p'}$ Fourier-convolution bound for $\widehat{\mu}$. -/
noncomputable def restrictKernel (φ : R2 → R2) (α₁ α₂ c d a_exp ε : ℝ)
    (hε : 0 < ε) (w : ℂ) (x : R4) : ℂ :=
  Complex.exp (-((ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
    fourierMeasureUnnorm (singularMeasure φ α₁ α₂ c d) x *
    ((2 * π : ℂ) * gsGauss hε (2 - stripMap a_exp w) (sndR2 x))

theorem restrictKernel_def (φ : R2 → R2) (α₁ α₂ c d a_exp ε : ℝ) (hε : 0 < ε) (w : ℂ) (x : R4) :
    restrictKernel φ α₁ α₂ c d a_exp ε hε w x =
      Complex.exp (-((ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
        fourierMeasureUnnorm (singularMeasure φ α₁ α₂ c d) x *
        ((2 * π : ℂ) * gsGauss hε (2 - stripMap a_exp w) (sndR2 x)) := by
  rw [restrictKernel]

theorem restrictKernel_at_theta {φ : R2 → R2} {α₁ α₂ c d a_exp ε : ℝ} (hε : 0 < ε)
    (ha0 : 0 < a_exp) (x : R4) :
    restrictKernel φ α₁ α₂ c d a_exp ε hε (((a_exp / (2 + a_exp) : ℝ) : ℂ)) x =
      Complex.exp (-((ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
        fourierMeasureUnnorm (singularMeasure φ α₁ α₂ c d) x := by
  have hzeta : 2 - stripMap a_exp (((a_exp / (2 + a_exp) : ℝ) : ℂ)) = 2 := by
    rw [stripMap_def]
    have h2a : 2 + a_exp ≠ 0 := by linarith
    have heq : 2 - (-a_exp + (2 + a_exp) * (a_exp / (2 + a_exp))) = 2 := by
      field_simp [h2a]; ring
    calc (2 : ℂ) - (-((a_exp : ℝ) : ℂ) + ((2 + a_exp : ℝ) : ℂ) *
            ((a_exp / (2 + a_exp) : ℝ) : ℂ))
        = ((2 - (-a_exp + (2 + a_exp) * (a_exp / (2 + a_exp))) : ℝ) : ℂ) := by
            push_cast; ring
      _ = 2 := by rw [heq]; norm_num
  rw [restrictKernel_def, hzeta, gsGauss_two hε]
  have h2pi : (2 * π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_one_div_cancel h2pi, mul_one]

theorem continuous_restrictKernel {φ : R2 → R2} {α₁ α₂ c d a_exp ε : ℝ} (hε : 0 < ε)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (ha0 : 0 ≤ a_exp) (ha1 : a_exp ≤ 1 / 3)
    {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    Continuous (restrictKernel φ α₁ α₂ c d a_exp ε hε w) := by
  have : IsFiniteMeasure (singularMeasure φ α₁ α₂ c d) :=
    isFiniteMeasure_singularMeasure hα₁ hα₂
  have hre := stripMap_re_bounds ha0 ha1 hw
  have h1 : Continuous fun x : R4 ↦ Complex.exp (-((ε * ‖x‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  have h2 : Continuous (fourierMeasureUnnorm (singularMeasure φ α₁ α₂ c d)) :=
    continuous_fourierMeasureUnnorm
  have h3 : Continuous fun x : R4 ↦
      (2 * π : ℂ) * gsGauss hε (2 - stripMap a_exp w) (sndR2 x) :=
    continuous_const.mul ((continuous_gsGauss hε (by linarith [hre.1])).comp continuous_sndR2)
  have hfn : restrictKernel φ α₁ α₂ c d a_exp ε hε w = fun x : R4 ↦
      Complex.exp (-((ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
        fourierMeasureUnnorm (singularMeasure φ α₁ α₂ c d) x *
        ((2 * π : ℂ) * gsGauss hε (2 - stripMap a_exp w) (sndR2 x)) := by
    ext x; rw [restrictKernel_def]
  rw [hfn]
  exact (h1.mul h2).mul h3

theorem exists_strip_bound_restrictKernel {φ : R2 → R2} {α₁ α₂ c d a_exp ε : ℝ}
    (hε : 0 < ε) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (ha0 : 0 ≤ a_exp) (ha1 : a_exp ≤ 1 / 3) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ w ∈ verticalClosedStrip 0 1, ∀ x : R4,
        ‖restrictKernel φ α₁ α₂ c d a_exp ε hε w x‖ ≤
          C * ((1 + ‖x‖) * Real.exp (-(ε * ‖x‖ ^ 2))) * Real.exp (a * |w.im|) := by
  have : IsFiniteMeasure (singularMeasure φ α₁ α₂ c d) :=
    isFiniteMeasure_singularMeasure hα₁ hα₂
  obtain ⟨Cgs, ags, hCgs, hags, hgs_bd⟩ := exists_norm_gsGauss_strip_bound hε
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  refine ⟨(2 * π) * μ.real univ * Cgs, ags * (2 + a_exp), by positivity, by positivity,
    fun w hw x ↦ ?_⟩
  have hre := stripMap_re_bounds ha0 ha1 hw
  have him : |(2 - stripMap a_exp w).im| = (2 + a_exp) * |w.im| := by
    rw [stripMap_def, sub_im, im_ofNat, add_im, neg_im, ofReal_im, mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero, neg_zero, zero_add, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + a_exp)]
  have hgs := hgs_bd (2 - stripMap a_exp w) (by linarith [hre.1]) (by linarith [hre.2]) (sndR2 x)
  rw [him] at hgs
  have h1u : 1 + ‖sndR2 x‖ ≤ 1 + ‖x‖ := by linarith [norm_sndR2_le x]
  have hgs2 : ‖gsGauss hε (2 - stripMap a_exp w) (sndR2 x)‖ ≤
      Cgs * (1 + ‖x‖) * Real.exp (ags * (2 + a_exp) * |w.im|) :=
    hgs.trans (by
      rw [show ags * ((2 + a_exp) * |w.im|) = ags * (2 + a_exp) * |w.im| by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1u hCgs) (Real.exp_pos _).le)
  have hexp_norm : ‖Complex.exp (-((ε * ‖x‖ ^ 2 : ℝ) : ℂ))‖ = Real.exp (-(ε * ‖x‖ ^ 2)) := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  have h2pi_norm : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [restrictKernel_def, norm_mul, norm_mul, norm_mul, hexp_norm, h2pi_norm]
  calc Real.exp (-(ε * ‖x‖ ^ 2)) * ‖fourierMeasureUnnorm μ x‖ *
        (2 * π * ‖gsGauss hε (2 - stripMap a_exp w) (sndR2 x)‖)
      ≤ Real.exp (-(ε * ‖x‖ ^ 2)) * μ.real univ *
          (2 * π * (Cgs * (1 + ‖x‖) * Real.exp (ags * (2 + a_exp) * |w.im|))) := by
        gcongr
        exact norm_fourierMeasureUnnorm_le x
    _ = (2 * π * μ.real univ * Cgs) * ((1 + ‖x‖) * Real.exp (-(ε * ‖x‖ ^ 2))) *
          Real.exp (ags * (2 + a_exp) * |w.im|) := by ring

theorem integrable_restrictKernel {φ : R2 → R2} {α₁ α₂ c d a_exp ε : ℝ} (hε : 0 < ε)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (ha0 : 0 ≤ a_exp) (ha1 : a_exp ≤ 1 / 3)
    {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    Integrable (restrictKernel φ α₁ α₂ c d a_exp ε hε w) volume := by
  obtain ⟨C, a, hC, _, hbd⟩ := exists_strip_bound_restrictKernel (φ := φ) (c := c) (d := d)
    hε hα₁ hα₂ ha0 ha1
  refine ((integrable_one_add_norm_cexp_neg_sq_R4 hε).const_mul (C * Real.exp (a * |w.im|))).mono'
    (continuous_restrictKernel hε hα₁ hα₂ ha0 ha1 hw).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (hbd w hw x).trans_eq (by ring)

theorem continuousOn_and_differentiableOn_restrictCLM
    {φ : R2 → R2} {α₁ α₂ c d a_exp ε : ℝ} (hε : 0 < ε)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (ha0 : 0 ≤ a_exp) (ha1 : a_exp ≤ 1 / 3)
    (T : ℂ → Lp ℂ 2 (volume : Measure R4) →L[ℂ] Lp ℂ 2 (volume : Measure R4))
    (hT : ∀ w (hw : w ∈ verticalClosedStrip 0 1),
      T w = Microlocal.convCLM (restrictKernel φ α₁ α₂ c d a_exp ε hε w)
        (integrable_restrictKernel hε hα₁ hα₂ ha0 ha1 hw))
    (f g : Lp ℂ 2 (volume : Measure R4)) :
    ContinuousOn (fun w ↦ ⟪g, T w f⟫_ℂ) (verticalClosedStrip 0 1) ∧
      DifferentiableOn ℂ (fun w ↦ ⟪g, T w f⟫_ℂ) (verticalStrip 0 1) := by
  have : IsFiniteMeasure (singularMeasure φ α₁ α₂ c d) :=
    isFiniteMeasure_singularMeasure hα₁ hα₂
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  let corr : R4 → ℂ := fun t ↦ ∫ x : R4, starRingEnd ℂ (g x) * f (x - t)
  have hcorr_bd : ∀ t : R4, ‖corr t‖ ≤ ‖g‖ * ‖f‖ := Microlocal.norm_integral_conj_mul_sub_le f g
  have hcorr_meas : AEStronglyMeasurable corr volume := by
    have hmeas : AEStronglyMeasurable
        (fun p : R4 × R4 ↦ starRingEnd ℂ (g p.1) * f (p.1 - p.2)) (volume.prod volume) :=
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g)).comp_fst).mul
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume))
    exact (hmeas.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
  have hinner_eq : ∀ w ∈ verticalClosedStrip 0 1,
      ⟪g, T w f⟫_ℂ = ∫ t : R4, restrictKernel φ α₁ α₂ c d a_exp ε hε w t * corr t := by
    intro w hw
    rw [hT w hw]
    exact Microlocal.inner_convCLM_eq_integral _ f g
  obtain ⟨C₀, a₀, hC₀, ha₀, hstrip⟩ :=
    exists_strip_bound_restrictKernel (φ := φ) (c := c) (d := d) hε hα₁ hα₂ ha0 ha1
  have him_ball : ∀ {w₀ w : ℂ}, ‖w - w₀‖ < 1 → |w.im| ≤ |w₀.im| + 1 := by
    intro w₀ w h2
    have h1 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
    have h4 : |w.im| ≤ |w₀.im| + |w.im - w₀.im| := by
      have := abs_add_le w₀.im (w.im - w₀.im); rwa [add_sub_cancel] at this
    linarith
  have hker_meas : ∀ w ∈ verticalClosedStrip 0 1, AEStronglyMeasurable
      (fun t : R4 ↦ restrictKernel φ α₁ α₂ c d a_exp ε hε w t * corr t) volume := fun w hw ↦
    (continuous_restrictKernel hε hα₁ hα₂ ha0 ha1 hw).aestronglyMeasurable.mul hcorr_meas
  constructor
  · intro w₀ hw₀
    let B : ℝ := C₀ * Real.exp (a₀ * (|w₀.im| + 1)) * (‖g‖ * ‖f‖)
    have hlocal : ContinuousOn
        (fun w ↦ ∫ t : R4, restrictKernel φ α₁ α₂ c d a_exp ε hε w t * corr t)
        (verticalClosedStrip 0 1 ∩ Metric.ball w₀ 1) := by
      refine continuousOn_of_dominated
        (bound := fun t : R4 ↦ B * ((1 + ‖t‖) * Real.exp (-(ε * ‖t‖ ^ 2)))) ?_ ?_
        ((integrable_one_add_norm_cexp_neg_sq_R4 hε).const_mul B) ?_
      · intro w hw
        exact hker_meas w hw.1
      · intro w hw
        refine Filter.Eventually.of_forall fun t ↦ ?_
        have him := him_ball (show ‖w - w₀‖ < 1 by
          simpa [Metric.mem_ball, dist_eq_norm] using hw.2)
        have h1 := hstrip w hw.1 t
        have h2 : Real.exp (a₀ * |w.im|) ≤ Real.exp (a₀ * (|w₀.im| + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him ha₀)
        rw [norm_mul]
        calc ‖restrictKernel φ α₁ α₂ c d a_exp ε hε w t‖ * ‖corr t‖
            ≤ (C₀ * ((1 + ‖t‖) * Real.exp (-(ε * ‖t‖ ^ 2))) *
                  Real.exp (a₀ * (|w₀.im| + 1))) * (‖g‖ * ‖f‖) := by
              refine mul_le_mul (h1.trans ?_) (hcorr_bd t) (norm_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = B * ((1 + ‖t‖) * Real.exp (-(ε * ‖t‖ ^ 2))) := by dsimp only [B]; ring
      · refine Filter.Eventually.of_forall fun t ↦ ?_
        have hgs_cont : ContinuousOn
            (fun w ↦ gsGauss hε (2 - stripMap a_exp w) (sndR2 t))
            (verticalClosedStrip 0 1 ∩ Metric.ball w₀ 1) := by
          have hdiff_gs : DifferentiableOn ℂ
              (fun w ↦ gsGauss hε (2 - stripMap a_exp w) (sndR2 t))
              (verticalClosedStrip 0 1) := fun w hw ↦ by
            have hre := stripMap_re_bounds ha0 ha1 hw
            have hlin : DifferentiableAt ℂ (fun ζ : ℂ ↦ 2 - stripMap a_exp ζ) w :=
              (differentiableAt_const 2).sub
                ((differentiableAt_const _).add (differentiableAt_id.const_mul _))
            exact ((differentiableOn_gsGauss hε (sndR2 t) (2 - stripMap a_exp w)
              (show -1 < (2 - stripMap a_exp w).re by linarith [hre.1])).comp w
              hlin.differentiableWithinAt fun ζ hζ ↦
                show -1 < (2 - stripMap a_exp ζ).re by
                  linarith [(stripMap_re_bounds ha0 ha1 hζ).1])
          exact hdiff_gs.continuousOn.mono Set.inter_subset_left
        have hc : ContinuousOn (fun _ : ℂ ↦
            Complex.exp (-((ε * ‖t‖ ^ 2 : ℝ) : ℂ)) * fourierMeasureUnnorm μ t * (2 * π : ℂ))
            (verticalClosedStrip 0 1 ∩ Metric.ball w₀ 1) := continuousOn_const
        have hmul : ContinuousOn (fun w ↦
            (Complex.exp (-((ε * ‖t‖ ^ 2 : ℝ) : ℂ)) * fourierMeasureUnnorm μ t * (2 * π : ℂ)) *
              gsGauss hε (2 - stripMap a_exp w) (sndR2 t) * corr t)
            (verticalClosedStrip 0 1 ∩ Metric.ball w₀ 1) :=
          (hc.mul hgs_cont).mul continuousOn_const
        refine hmul.congr fun w _ ↦ ?_
        rw [restrictKernel_def]
        ring
    have h1 : ContinuousWithinAt
        (fun w ↦ ∫ t : R4, restrictKernel φ α₁ α₂ c d a_exp ε hε w t * corr t)
        (verticalClosedStrip 0 1) w₀ :=
      (continuousWithinAt_inter (Metric.ball_mem_nhds w₀ zero_lt_one)).mp
        (hlocal w₀ ⟨hw₀, Metric.mem_ball_self zero_lt_one⟩)
    exact h1.congr hinner_eq (hinner_eq w₀ hw₀)
  · classical
    intro w₀ hw₀
    have hstrip_open : IsOpen (verticalStrip 0 1) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.isOpen_iff.mp hstrip_open w₀ hw₀
    let δ : ℝ := min δ₁ (1 / (24 * (2 + a_exp)))
    have hδ : 0 < δ := lt_min hδ₁ (by positivity)
    have hball_closed : Metric.ball w₀ δ ⊆ verticalClosedStrip 0 1 := fun z hz ↦
      have hzs := ((Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub) hz
      ⟨hzs.1.le, hzs.2.le⟩
    have hw₀_re :=
      stripMap_re_bounds ha0 ha1 (⟨hw₀.1.le, hw₀.2.le⟩ : w₀ ∈ verticalClosedStrip 0 1)
    obtain ⟨M_gs, hM_gs, hgs_deriv⟩ :=
      exists_hasDerivAt_gsGauss_bound hε (w₀ := 2 - stripMap a_exp w₀) hw₀_re.1 hw₀_re.2
    let F : ℂ → R4 → ℂ := fun w t ↦
      if w ∈ verticalClosedStrip 0 1 then
        restrictKernel φ α₁ α₂ c d a_exp ε hε w t * corr t
      else 0
    let F' : ℂ → R4 → ℂ := fun w t ↦
      Complex.exp (-((ε * ‖t‖ ^ 2 : ℝ) : ℂ)) * fourierMeasureUnnorm μ t * (2 * π : ℂ) *
        (-(2 + a_exp : ℂ) * deriv (fun ζ ↦ gsGauss hε ζ (sndR2 t)) (2 - stripMap a_exp w)) *
        corr t
    have hF_deriv_ball : ∀ t : R4, ∀ w ∈ Metric.ball w₀ δ,
        HasDerivAt (fun ζ ↦ F ζ t) (F' w t) w := by
      intro t w hw
      have hw_ball24 :
          2 - stripMap a_exp w ∈ Metric.ball (2 - stripMap a_exp w₀) (1 / 24) := by
        rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
        have hsub : (2 - stripMap a_exp w) - (2 - stripMap a_exp w₀) =
            -((2 + a_exp : ℝ) : ℂ) * (w - w₀) := by
          simp only [stripMap_def]; push_cast; ring
        rw [hsub, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + a_exp)]
        have hlt : ‖w - w₀‖ < 1 / (24 * (2 + a_exp)) :=
          hw.trans_le (min_le_right _ _)
        calc (2 + a_exp) * ‖w - w₀‖ < (2 + a_exp) * (1 / (24 * (2 + a_exp))) :=
              mul_lt_mul_of_pos_left hlt (by linarith)
          _ = 1 / 24 := by field_simp [(by linarith : 2 + a_exp ≠ 0)]
      have hlin : HasDerivAt (fun ζ : ℂ ↦ 2 - stripMap a_exp ζ) (-(2 + a_exp : ℂ)) w := by
        have h1 : HasDerivAt (fun ζ : ℂ ↦ -((a_exp : ℝ) : ℂ) + ((2 + a_exp : ℝ) : ℂ) * ζ)
            ((2 + a_exp : ℝ) : ℂ) w := by
          simpa using ((hasDerivAt_id w).const_mul ((2 + a_exp : ℝ) : ℂ)).const_add
            (-((a_exp : ℝ) : ℂ))
        have h2 : HasDerivAt (fun ζ : ℂ ↦ (2 : ℂ) -
            (-((a_exp : ℝ) : ℂ) + ((2 + a_exp : ℝ) : ℂ) * ζ)) (-(2 + a_exp : ℂ)) w := by
          refine ((hasDerivAt_const w (2 : ℂ)).sub h1).congr_deriv ?_
          push_cast; ring
        exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ ↦ by
          simp [stripMap_def])
      have hcomp := (hgs_deriv (sndR2 t) (2 - stripMap a_exp w) hw_ball24).1.comp w hlin
      have hmul := ((hcomp.const_mul
        (Complex.exp (-((ε * ‖t‖ ^ 2 : ℝ) : ℂ)) * fourierMeasureUnnorm μ t * (2 * π : ℂ))).mul_const
        (corr t))
      have hderiv_eq : Complex.exp (-((ε * ‖t‖ ^ 2 : ℝ) : ℂ)) * fourierMeasureUnnorm μ t *
            (2 * π : ℂ) *
          (deriv (fun ζ ↦ gsGauss hε ζ (sndR2 t)) (2 - stripMap a_exp w) *
            (-(2 + a_exp : ℂ))) * corr t = F' w t := by
        dsimp only [F']; ring
      rw [hderiv_eq] at hmul
      have hw_open : w ∈ verticalStrip 0 1 :=
        ((Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub) hw
      have hev : (fun ζ ↦ F ζ t) =ᶠ[𝓝 w] fun ζ ↦
          Complex.exp (-((ε * ‖t‖ ^ 2 : ℝ) : ℂ)) * fourierMeasureUnnorm μ t * (2 * π : ℂ) *
            gsGauss hε (2 - stripMap a_exp ζ) (sndR2 t) * corr t := by
        refine Filter.eventually_of_mem (hstrip_open.mem_nhds hw_open) fun ζ hζ ↦ ?_
        have hζc : ζ ∈ verticalClosedStrip 0 1 := ⟨hζ.1.le, hζ.2.le⟩
        simp only [F, hζc, ↓reduceIte, restrictKernel_def]
        ring
      exact hmul.congr_of_eventuallyEq hev
    have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) volume := fun w ↦ by
      by_cases hw : w ∈ verticalClosedStrip 0 1
      · refine (hker_meas w hw).congr (Filter.Eventually.of_forall fun t ↦ ?_)
        simp [F, hw]
      · refine aestronglyMeasurable_zero.congr (Filter.Eventually.of_forall fun t ↦ ?_)
        simp [F, hw]
    have hFw0_int : Integrable (F w₀) volume := by
      have hw₀c : w₀ ∈ verticalClosedStrip 0 1 := ⟨hw₀.1.le, hw₀.2.le⟩
      refine (((integrable_restrictKernel (φ := φ) (c := c) (d := d) hε hα₁ hα₂ ha0 ha1
        hw₀c).norm.mul_const (‖g‖ * ‖f‖))).mono' (hF_meas w₀)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [F, hw₀c, ↓reduceIte, norm_mul]
      exact mul_le_mul_of_nonneg_left (hcorr_bd t) (norm_nonneg _)
    have hF'_meas : AEStronglyMeasurable (F' w₀) volume := by
      obtain ⟨N₀, _⟩ := exists_nat_gt (1 / δ)
      let seq : ℕ → R4 → ℂ := fun n t ↦
        (((n + N₀ + 1 : ℕ) : ℝ) : ℂ) *
          (F (w₀ + ((((n + N₀ + 1 : ℕ) : ℝ)⁻¹) : ℂ)) t - F w₀ t)
      have hseq_meas : ∀ n, AEStronglyMeasurable (seq n) volume := fun n ↦
        ((hF_meas _).sub (hF_meas w₀)).const_mul _
      have htend : ∀ t : R4, Tendsto (fun n ↦ seq n t) atTop (𝓝 (F' w₀ t)) := by
        intro t
        have hd := (hF_deriv_ball t w₀ (Metric.mem_ball_self hδ)).tendsto_slope_zero
        have hinv_tend :
            Tendsto (fun n : ℕ ↦ ((((n + N₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
          · have hnat : Tendsto (fun n : ℕ ↦ ((n + N₀ + 1 : ℕ) : ℝ)) atTop atTop := by
              have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
                (tendsto_add_atTop_nat (N₀ + 1))
              exact h.congr fun n ↦ by dsimp only [Function.comp_apply]; rw [add_assoc]
            have h1 : Tendsto (fun n : ℕ ↦ ((n + N₀ + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp hnat
            have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
            rw [Complex.ofReal_zero] at h2
            exact h2
          · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
        have hcomp := hd.comp hinv_tend
        refine hcomp.congr fun n ↦ ?_
        dsimp only [seq, Function.comp_apply]
        rw [smul_eq_mul, Complex.ofReal_inv, inv_inv]
      exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Filter.Eventually.of_forall htend)
    let M_bd : ℝ := (μ.real univ * (2 * π) * (2 + a_exp) * M_gs) * (‖g‖ * ‖f‖)
    let bound : R4 → ℝ := fun t ↦ M_bd * ((1 + ‖t‖) * Real.exp (-(ε * ‖t‖ ^ 2)))
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F) (F' := F') (x₀ := w₀) (s := Metric.ball w₀ δ) (bound := bound)
      (Metric.ball_mem_nhds w₀ hδ) (Filter.Eventually.of_forall hF_meas) hFw0_int hF'_meas
      (Filter.Eventually.of_forall fun t w hw ↦ by
        have hw_ball24 :
            2 - stripMap a_exp w ∈ Metric.ball (2 - stripMap a_exp w₀) (1 / 24) := by
          rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          have hsub : (2 - stripMap a_exp w) - (2 - stripMap a_exp w₀) =
              -((2 + a_exp : ℝ) : ℂ) * (w - w₀) := by
            simp only [stripMap_def]; push_cast; ring
          rw [hsub, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + a_exp)]
          have hlt : ‖w - w₀‖ < 1 / (24 * (2 + a_exp)) :=
            hw.trans_le (min_le_right _ _)
          calc (2 + a_exp) * ‖w - w₀‖ < (2 + a_exp) * (1 / (24 * (2 + a_exp))) :=
                mul_lt_mul_of_pos_left hlt (by linarith)
            _ = 1 / 24 := by field_simp [(by linarith : 2 + a_exp ≠ 0)]
        have hgs_bd := (hgs_deriv (sndR2 t) (2 - stripMap a_exp w) hw_ball24).2.trans
          (mul_le_mul_of_nonneg_left (by linarith [norm_sndR2_le t] :
            1 + ‖sndR2 t‖ ≤ 1 + ‖t‖) hM_gs)
        have hexp_norm : ‖Complex.exp (-((ε * ‖t‖ ^ 2 : ℝ) : ℂ))‖ =
            Real.exp (-(ε * ‖t‖ ^ 2)) := by
          rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        have h2pi_norm : ‖(2 * π : ℂ)‖ = 2 * π := by
          rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have h2a_norm : ‖-(2 + a_exp : ℂ)‖ = 2 + a_exp := by
          rw [norm_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_add, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
        dsimp only [F', bound]
        rw [norm_mul _ (corr t), norm_mul _ (_ * _), norm_mul _ (2 * π : ℂ),
          norm_mul _ (fourierMeasureUnnorm μ t), norm_mul (-(2 + a_exp : ℂ)),
          hexp_norm, h2pi_norm, h2a_norm]
        calc Real.exp (-(ε * ‖t‖ ^ 2)) * ‖fourierMeasureUnnorm μ t‖ * (2 * π) *
              ((2 + a_exp) *
                ‖deriv (fun ζ ↦ gsGauss hε ζ (sndR2 t)) (2 - stripMap a_exp w)‖) *
              ‖corr t‖
            ≤ Real.exp (-(ε * ‖t‖ ^ 2)) * μ.real univ * (2 * π) *
                ((2 + a_exp) * (M_gs * (1 + ‖t‖))) * (‖g‖ * ‖f‖) := by
              gcongr
              · exact norm_fourierMeasureUnnorm_le t
              · exact hcorr_bd t
          _ = M_bd * ((1 + ‖t‖) * Real.exp (-(ε * ‖t‖ ^ 2))) := by dsimp only [M_bd]; ring)
      ((integrable_one_add_norm_cexp_neg_sq_R4 hε).const_mul M_bd)
      (Filter.Eventually.of_forall fun t w hw ↦ hF_deriv_ball t w hw)
    exact (hderiv.2.differentiableAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hδ) fun w hw ↦ by
        have hwc := hball_closed hw
        rw [hinner_eq w hwc]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp [F, hwc])).differentiableWithinAt

theorem norm_restrictKernel_left_le {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ} {n₁ n₂ : ℕ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    (hdeg : HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂) (hH4 : HasHypH4 α₁ α₂ m n₁ n₂) :
    ∃ M₀ c₀ : ℝ, 0 ≤ M₀ ∧ 0 ≤ c₀ ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (t : ℝ) (x : R4),
        ‖restrictKernel φ α₁ α₂ c d ((α₁ + α₂) / m) ε hε (Complex.I * (t : ℂ)) x‖ ≤
          M₀ * Real.exp (c₀ * |t|) := by
  obtain ⟨hα₁, hα₂, _, hm_le, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hm_pos : 0 < m := by linarith
  set a_exp : ℝ := (α₁ + α₂) / m
  have ha0 : 0 < a_exp := div_pos (add_pos hα₁ hα₂) hm_pos
  have ha1 : a_exp ≤ 1 := by
    dsimp [a_exp]; rw [div_le_one hm_pos]; linarith
  obtain ⟨Cμ, hCμ, hdecay⟩ :=
    exists_fourierMeasureUnnorm_singularMeasure_bound hH1 hH2 hH3 hdeg hH4
  obtain ⟨Ca, hCa, hgs_left⟩ := exists_norm_two_pi_gsGauss_re_two_add_le ha0 ha1
  obtain ⟨B₀, c₀', hB₀, hc₀', _, hgam_left⟩ := exists_exp_bound_gamma_left_line hα₁ hα₂ hm_le
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  let M₀ : ℝ := max (μ.real univ) Cμ * (1 + Ca) * B₀
  refine ⟨M₀, c₀' * (2 + a_exp), by positivity, by positivity, fun {ε} hε hε1 t x ↦ ?_⟩
  let y : ℝ := (2 + a_exp) * t
  have hz_eq :
      stripMap a_exp (Complex.I * (t : ℂ)) = -((a_exp : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    simp only [stripMap_def, y]; push_cast; ring
  have hgs := hgs_left hε y (sndR2 x)
  have hgam := hgam_left y
  rw [← hz_eq] at hgs hgam
  have hexp1 : ‖Complex.exp (-((ε * ‖x‖ ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg _)))
  have hsqrt_pow : ε ^ (a_exp / 2) = (Real.sqrt ε) ^ a_exp := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring
  have hsqrt_le1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hterm : ‖fourierMeasureUnnorm μ x‖ *
      ‖(2 * π : ℂ) * gsGauss hε (2 - stripMap a_exp (Complex.I * (t : ℂ))) (sndR2 x)‖ ≤
      max (μ.real univ) Cμ * (1 + Ca) *
        ‖(2 : ℂ) ^ (stripMap a_exp (Complex.I * (t : ℂ)) / 2 + 1) /
          Complex.Gamma (1 - stripMap a_exp (Complex.I * (t : ℂ)) / 2)‖ := by
    rcases lt_or_ge ‖sndR2 x‖ (Real.sqrt ε) with hlt | hge
    · have hp1 : ‖sndR2 x‖ ^ a_exp ≤ ε ^ (a_exp / 2) := by
        rw [hsqrt_pow]
        exact Real.rpow_le_rpow (norm_nonneg _) hlt.le ha0.le
      have hp2 : ε ^ (a_exp / 2) ≤ 1 := by
        rw [hsqrt_pow]
        exact Real.rpow_le_one (Real.sqrt_nonneg _) hsqrt_le1 ha0.le
      have hgs2 :
          ‖(2 * π : ℂ) * gsGauss hε (2 - stripMap a_exp (Complex.I * (t : ℂ))) (sndR2 x)‖ ≤
          ‖(2 : ℂ) ^ (stripMap a_exp (Complex.I * (t : ℂ)) / 2 + 1) /
            Complex.Gamma (1 - stripMap a_exp (Complex.I * (t : ℂ)) / 2)‖ * (1 + Ca) := by
        refine hgs.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        nlinarith [mul_le_mul_of_nonneg_left hp2 hCa]
      have hmu_le : ‖fourierMeasureUnnorm μ x‖ ≤ max (μ.real univ) Cμ :=
        (norm_fourierMeasureUnnorm_le x).trans (le_max_left _ _)
      calc ‖fourierMeasureUnnorm μ x‖ *
            ‖(2 * π : ℂ) * gsGauss hε (2 - stripMap a_exp (Complex.I * (t : ℂ))) (sndR2 x)‖
          ≤ max (μ.real univ) Cμ *
              (‖(2 : ℂ) ^ (stripMap a_exp (Complex.I * (t : ℂ)) / 2 + 1) /
                Complex.Gamma (1 - stripMap a_exp (Complex.I * (t : ℂ)) / 2)‖ * (1 + Ca)) :=
            mul_le_mul hmu_le hgs2 (norm_nonneg _) (by positivity)
        _ = max (μ.real univ) Cμ * (1 + Ca) *
              ‖(2 : ℂ) ^ (stripMap a_exp (Complex.I * (t : ℂ)) / 2 + 1) /
                Complex.Gamma (1 - stripMap a_exp (Complex.I * (t : ℂ)) / 2)‖ := by ring
    · have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have hne0 : sndR2 x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hsqrt_pos hge)
      have hμ_dec : ‖fourierMeasureUnnorm μ x‖ ≤ Cμ * ‖sndR2 x‖ ^ (-a_exp) := by
        have hd := hdecay (fstR2 x) (sndR2 x) hne0
        rw [joinR2_fstR2_sndR2] at hd
        refine hd.trans_eq ?_
        congr 2; dsimp [a_exp]; ring
      have hp1 : ε ^ (a_exp / 2) ≤ ‖sndR2 x‖ ^ a_exp := by
        rw [hsqrt_pow]
        exact Real.rpow_le_rpow hsqrt_pos.le hge ha0.le
      have hgs2 :
          ‖(2 * π : ℂ) * gsGauss hε (2 - stripMap a_exp (Complex.I * (t : ℂ))) (sndR2 x)‖ ≤
          ‖(2 : ℂ) ^ (stripMap a_exp (Complex.I * (t : ℂ)) / 2 + 1) /
            Complex.Gamma (1 - stripMap a_exp (Complex.I * (t : ℂ)) / 2)‖ *
            ((1 + Ca) * ‖sndR2 x‖ ^ a_exp) := by
        refine hgs.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        nlinarith [mul_le_mul_of_nonneg_left hp1 hCa]
      have hcancel : ‖sndR2 x‖ ^ (-a_exp) * ‖sndR2 x‖ ^ a_exp = 1 := by
        rw [← Real.rpow_add (norm_pos_iff.mpr hne0), neg_add_cancel, Real.rpow_zero]
      calc ‖fourierMeasureUnnorm μ x‖ *
            ‖(2 * π : ℂ) * gsGauss hε (2 - stripMap a_exp (Complex.I * (t : ℂ))) (sndR2 x)‖
          ≤ (Cμ * ‖sndR2 x‖ ^ (-a_exp)) *
              (‖(2 : ℂ) ^ (stripMap a_exp (Complex.I * (t : ℂ)) / 2 + 1) /
                Complex.Gamma (1 - stripMap a_exp (Complex.I * (t : ℂ)) / 2)‖ *
                ((1 + Ca) * ‖sndR2 x‖ ^ a_exp)) :=
            mul_le_mul hμ_dec hgs2 (norm_nonneg _) (by positivity)
        _ = Cμ * (1 + Ca) *
              ‖(2 : ℂ) ^ (stripMap a_exp (Complex.I * (t : ℂ)) / 2 + 1) /
                Complex.Gamma (1 - stripMap a_exp (Complex.I * (t : ℂ)) / 2)‖ *
              (‖sndR2 x‖ ^ (-a_exp) * ‖sndR2 x‖ ^ a_exp) := by ring
        _ ≤ max (μ.real univ) Cμ * (1 + Ca) *
              ‖(2 : ℂ) ^ (stripMap a_exp (Complex.I * (t : ℂ)) / 2 + 1) /
                Complex.Gamma (1 - stripMap a_exp (Complex.I * (t : ℂ)) / 2)‖ := by
            rw [hcancel, mul_one]
            gcongr
            exact le_max_right _ _
  have hy_abs : c₀' * |y| = c₀' * (2 + a_exp) * |t| := by
    dsimp only [y]
    rw [abs_mul, abs_of_nonneg (by linarith)]
    ring
  rw [restrictKernel_def, norm_mul, norm_mul, mul_assoc (‖Complex.exp _‖)]
  calc ‖Complex.exp (-((ε * ‖x‖ ^ 2 : ℝ) : ℂ))‖ *
        (‖fourierMeasureUnnorm μ x‖ *
          ‖(2 * π : ℂ) * gsGauss hε (2 - stripMap a_exp (Complex.I * (t : ℂ))) (sndR2 x)‖)
      ≤ 1 * (max (μ.real univ) Cμ * (1 + Ca) *
          ‖(2 : ℂ) ^ (stripMap a_exp (Complex.I * (t : ℂ)) / 2 + 1) /
            Complex.Gamma (1 - stripMap a_exp (Complex.I * (t : ℂ)) / 2)‖) :=
        mul_le_mul hexp1 hterm (by positivity) zero_le_one
    _ ≤ max (μ.real univ) Cμ * (1 + Ca) * (B₀ * Real.exp (c₀' * |y|)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hgam (by positivity)
    _ = M₀ * Real.exp (c₀' * (2 + a_exp) * |t|) := by
        rw [hy_abs]; dsimp only [M₀]; ring

private lemma norm_fourierUnnorm_cexp_neg_mul_gsGauss_re_zero_le {ε : ℝ} (hε : 0 < ε)
    (y : ℝ) (v : R2) :
    ‖(2 * π : ℂ) * fourierUnnorm (fun x'' : R2 ↦
        Complex.exp (-((ε * ‖x''‖ ^ 2 : ℝ) : ℂ)) *
          gsGauss hε (-((y : ℂ) * Complex.I)) x'') v‖ ≤
      ((4 * π ^ 2 : ℝ) : ℝ) *
        ‖(2 : ℂ) ^ (-(2 + (y : ℂ) * Complex.I) / 2) /
          ((π : ℂ) * Complex.Gamma ((2 + (y : ℂ) * Complex.I) / 2))‖ := by
  let w : ℂ := -((y : ℂ) * Complex.I)
  let z : ℂ := 2 + (y : ℂ) * Complex.I
  have hw0 : -1 < w.re := by simp [w]
  have hw2 : w.re < 2 := by simp [w]
  let pref : ℂ := (2 : ℂ) ^ (w / 2) / (((4 * π ^ 2 : ℝ) : ℂ) * Complex.Gamma (1 - w / 2))
  let H : R2 × R2 → ℂ := fun p ↦
    Complex.exp (-((⟪p.1, v⟫_ℝ : ℂ) * Complex.I)) * Complex.exp (-((ε * ‖p.1‖ ^ 2 : ℝ) : ℂ)) *
      (((‖p.2‖ : ℂ) ^ (-w)) *
        (Complex.exp (-((⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((ε * ‖p.2‖ ^ 2 : ℝ) : ℂ))))
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
    have hae : ∀ᵐ p : R2 × R2 ∂(volume.prod volume), p ∈ (univ ×ˢ ({0} : Set R2)ᶜ) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (compl_mem_ae_iff.mpr (measure_singleton (0 : R2)))] with p hp
      exact ⟨mem_univ _, hp⟩
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    have h1 : ContinuousOn (fun p : R2 × R2 ↦ (‖p.2‖ : ℂ) ^ (-w))
        (univ ×ˢ ({0} : Set R2)ᶜ) :=
      (Complex.continuous_ofReal.comp
        (continuous_norm.comp continuous_snd)).continuousOn.cpow_const
        fun _ hp ↦ Or.inl (by simpa using norm_pos_iff.mpr (mem_compl_singleton_iff.mp hp.2))
    have hc1 : Continuous (fun p : R2 × R2 ↦
        Complex.exp (-((⟪p.1, v⟫_ℝ : ℂ) * Complex.I)) *
          Complex.exp (-((ε * ‖p.1‖ ^ 2 : ℝ) : ℂ))) := by fun_prop
    have hc2 : Continuous (fun p : R2 × R2 ↦
        Complex.exp (-((⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((ε * ‖p.2‖ ^ 2 : ℝ) : ℂ))) := by fun_prop
    exact (hc1.continuousOn.mul (h1.mul hc2.continuousOn)).aestronglyMeasurable
      (MeasurableSet.univ.prod (measurableSet_singleton (0 : R2)).compl)
  have hH_int : Integrable H (volume.prod volume) := by
    have hdom : Integrable (fun p : R2 × R2 ↦
        Real.exp (-(ε * ‖p.1‖ ^ 2)) * Real.exp (-(ε * ‖p.2‖ ^ 2))) (volume.prod volume) :=
      (integrable_cexp_neg_mul_sq_R2 hε).mul_prod (integrable_cexp_neg_mul_sq_R2 hε)
    refine hdom.mono' hH_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [H]
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      show ‖Complex.exp (-((⟪p.1, v⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
        rw [Complex.norm_exp]; simp,
      show ‖Complex.exp (-((⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ = 1 by
        rw [Complex.norm_exp]; simp,
      one_mul, one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    have hpow1 : ‖(‖p.2‖ : ℂ) ^ (-w)‖ ≤ 1 := by
      by_cases hp2 : p.2 = 0
      · rw [hp2, norm_zero, Complex.ofReal_zero]
        by_cases hw_zero : -w = 0
        · simp [hw_zero]
        · simp [Complex.zero_cpow hw_zero]
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hp2)]
        simp [w]
    calc Real.exp (-(ε * ‖p.1‖ ^ 2)) * (‖(‖p.2‖ : ℂ) ^ (-w)‖ * Real.exp (-(ε * ‖p.2‖ ^ 2)))
        ≤ Real.exp (-(ε * ‖p.1‖ ^ 2)) * (1 * Real.exp (-(ε * ‖p.2‖ ^ 2))) := by
          gcongr
      _ = Real.exp (-(ε * ‖p.1‖ ^ 2)) * Real.exp (-(ε * ‖p.2‖ ^ 2)) := by ring
  have hft_eq : fourierUnnorm (fun x'' : R2 ↦
      Complex.exp (-((ε * ‖x''‖ ^ 2 : ℝ) : ℂ)) * gsGauss hε w x'') v =
      ((2 : ℂ) ^ (w / 2) / Complex.Gamma (1 - w / 2)) *
        ∫ s : R2, ((‖s‖ : ℂ) ^ (-w)) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) *
          gauss2D ε (v + s) := by
    rw [fourierUnnorm_apply]
    have hcongr : (fun x'' : R2 ↦ Complex.exp (-((⟪x'', v⟫_ℝ : ℂ) * Complex.I)) *
        (Complex.exp (-((ε * ‖x''‖ ^ 2 : ℝ) : ℂ)) * gsGauss hε w x'')) =
        fun x'' : R2 ↦ pref * ∫ s : R2, H (x'', s) := by
      ext x''
      rw [gsGauss_eq_fourier_integral hε hw0 hw2]
      change Complex.exp (-((⟪x'', v⟫_ℝ : ℂ) * Complex.I)) *
          (Complex.exp (-((ε * ‖x''‖ ^ 2 : ℝ) : ℂ)) * (pref * ∫ s : R2, _)) =
        pref * ∫ s : R2, H (x'', s)
      rw [mul_left_comm (Complex.exp (-((ε * ‖x''‖ ^ 2 : ℝ) : ℂ))) pref,
        mul_left_comm (Complex.exp (-((⟪x'', v⟫_ℝ : ℂ) * Complex.I))) pref]
      congr 1
      rw [← integral_const_mul, ← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [H]
      simp_rw [neg_mul]
      ring
    rw [hcongr, integral_const_mul, MeasureTheory.integral_integral_swap hH_int]
    have hinner : ∫ s : R2, ∫ x'' : R2, H (x'', s) =
        ((4 * π ^ 2 : ℝ) : ℂ) * ∫ s : R2, ((‖s‖ : ℂ) ^ (-w)) *
          Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) * gauss2D ε (v + s) := by
      rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      have hsplit : (fun x'' : R2 ↦ H (x'', s)) = fun x'' : R2 ↦
          ((‖s‖ : ℂ) ^ (-w) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ))) *
            (Complex.exp (-((⟪x'', v + s⟫_ℝ : ℂ) * Complex.I)) *
              Complex.exp (-((ε * ‖x''‖ ^ 2 : ℝ) : ℂ))) := by
        ext x''
        have hexp : Complex.exp (-((⟪x'', v + s⟫_ℝ : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-((⟪x'', v⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((⟪s, x''⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
          rw [inner_add_right, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add,
            real_inner_comm s x'']
        dsimp only [H]
        simp_rw [neg_mul] at hexp ⊢
        rw [hexp]
        ring
      dsimp only
      rw [hsplit, integral_const_mul, integral_cexp_neg_mul_sq_R2 hε (v + s)]
      ring
    rw [hinner, ← mul_assoc]
    congr 1
    dsimp only [pref]
    have h4pi_ne : ((4 * π ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))
    field_simp [h4pi_ne]
  have hpre_eq : (2 * π : ℂ) * ((2 : ℂ) ^ (w / 2) / Complex.Gamma (1 - w / 2)) =
      ((4 * π ^ 2 : ℝ) : ℂ) * ((2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2))) := by
    have hw_sub : 1 - w / 2 = z / 2 := by dsimp only [w, z]; ring
    have hw_pow : (2 : ℂ) ^ (w / 2) = (2 : ℂ) * (2 : ℂ) ^ (-z / 2) := by
      calc (2 : ℂ) ^ (w / 2) = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-z / 2) := by
            rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; dsimp only [w, z]; ring
        _ = (2 : ℂ) * (2 : ℂ) ^ (-z / 2) := by rw [Complex.cpow_one]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hw_sub, hw_pow]
    push_cast
    field_simp [hpi]
    ring
  have hint_le : ‖∫ s : R2, ((‖s‖ : ℂ) ^ (-w)) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) *
      gauss2D ε (v + s)‖ ≤ 1 := by
    calc ‖∫ s : R2, ((‖s‖ : ℂ) ^ (-w)) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) *
          gauss2D ε (v + s)‖
        ≤ ∫ s : R2, ‖((‖s‖ : ℂ) ^ (-w)) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) *
            gauss2D ε (v + s)‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ s : R2, ‖gauss2D ε (v + s)‖ := by
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
            norm_nonneg _) ((integrable_gauss2D hε).norm.comp_add_left v)
            (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
          have hpow1 : ‖(‖s‖ : ℂ) ^ (-w)‖ ≤ 1 := by
            by_cases hs : s = 0
            · subst hs; simp only [norm_zero, Complex.ofReal_zero]
              by_cases hw_zero : -w = 0
              · simp [hw_zero]
              · simp [Complex.zero_cpow hw_zero]
            · rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hs)]; simp [w]
          have hexp1 : Real.exp (-(ε * ‖s‖ ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg _)))
          calc ‖(‖s‖ : ℂ) ^ (-w)‖ * Real.exp (-(ε * ‖s‖ ^ 2)) * ‖gauss2D ε (v + s)‖
              ≤ 1 * 1 * ‖gauss2D ε (v + s)‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hpow1 hexp1 (Real.exp_pos _).le zero_le_one)
                  (norm_nonneg _)
            _ = ‖gauss2D ε (v + s)‖ := by ring
      _ = 1 := by
          rw [integral_add_left_eq_self (fun s : R2 ↦ ‖gauss2D ε s‖) v, integral_norm_gauss2D hε]
  rw [hft_eq, ← mul_assoc, hpre_eq, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc (4 * π ^ 2) * ‖(2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2))‖ *
        ‖∫ s : R2, ((‖s‖ : ℂ) ^ (-w)) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) *
          gauss2D ε (v + s)‖
      ≤ (4 * π ^ 2) * ‖(2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2))‖ * 1 :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = _ := mul_one _

theorem norm_fourier_restrictKernel_right_le {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ) :
    ∃ M₁ c₁ : ℝ, 0 ≤ M₁ ∧ 0 ≤ c₁ ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (t : ℝ) (η : R4),
        ‖𝓕 (restrictKernel φ α₁ α₂ c d ((α₁ + α₂) / m) ε hε (1 + Complex.I * (t : ℂ))) η‖ ≤
          M₁ * Real.exp (c₁ * |t|) := by
  obtain ⟨hα₁, hα₂, _, hm_le, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  obtain ⟨hac, hcσ, hσd, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  have hm_pos : 0 < m := by linarith
  set a_exp : ℝ := (α₁ + α₂) / m
  have ha0 : 0 ≤ a_exp := (div_pos (add_pos hα₁ hα₂) hm_pos).le
  have ha1 : a_exp ≤ 1 / 3 := by
    dsimp [a_exp]; rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  obtain ⟨B₁, c₁', hB₁, hc₁', _, hgam_right⟩ := exists_exp_bound_gamma_right_line hα₁ hα₂ hm_le
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  have hV1_sub_V : sectorV1 α₁ α₂ c d ⊆ sectorV α₁ α₂ a b := by
    intro x hx
    rcases mem_sectorV1_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
    exact mem_sectorV_iff.mpr ⟨s, ⟨lt_trans hac hs.1, lt_trans hs.2 hdb⟩, t, ht.1, rfl⟩
  have hφ_cont : ContinuousOn φ (sectorV1 α₁ α₂ c d) :=
    ((hasHypH1_iff φ α₁ α₂ a b).mp hH1).continuousOn.mono hV1_sub_V
  refine ⟨(4 * π ^ 2) ^ 2 * B₁, c₁' * (2 + a_exp), by positivity, by positivity,
    fun {ε} hε t η ↦ ?_⟩
  let y : ℝ := (2 + a_exp) * t
  have hw_eq : 2 - stripMap a_exp (1 + Complex.I * (t : ℂ)) = -((y : ℂ) * Complex.I) := by
    simp only [stripMap_def, y]; push_cast; ring
  have hw_mem : (1 + Complex.I * (t : ℂ)) ∈ verticalClosedStrip 0 1 := by
    simp [verticalClosedStrip]
  let ξ : R4 := (2 * π : ℝ) • η
  have hfour_eq :
      𝓕 (restrictKernel φ α₁ α₂ c d a_exp ε hε (1 + Complex.I * (t : ℂ))) η =
        fourierUnnorm
          (restrictKernel φ α₁ α₂ c d a_exp ε hε (1 + Complex.I * (t : ℂ))) ξ := by
    rw [Real.fourier_eq, fourierUnnorm_apply]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [ξ]
    rw [Circle.smul_def, Real.fourierChar_apply, inner_smul_right, smul_eq_mul]
    congr 2; push_cast; ring
  rw [hfour_eq, fourierUnnorm_apply, integral_R4_eq_prod]
  let ξ' : R2 := fstR2 ξ
  let ξ'' : R2 := sndR2 ξ
  let V₁ : Set R2 := sectorV1 α₁ α₂ c d
  have hV₁_meas : MeasurableSet V₁ := (isOpen_sectorV1 hα₁.ne').measurableSet
  have hV₁_fin : volume V₁ < (∞ : ℝ≥0∞) := by
    have h :=
      (isFiniteMeasure_singularMeasure (φ := φ) (c := c) (d := d) hα₁ hα₂).measure_univ_lt_top
    have hjoin : ContinuousOn (fun x : R2 ↦ joinR2 x (φ x)) V₁ :=
      continuous_joinR2.comp_continuousOn (continuousOn_id.prodMk hφ_cont)
    rw [singularMeasure_def, singularMeasureU_def,
      Measure.map_apply_of_aemeasurable (hjoin.aemeasurable hV₁_meas) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ] at h
    exact h
  let μV₁ : Measure R2 := volume.restrict V₁
  have : IsFiniteMeasure μV₁ := ⟨by simpa [μV₁] using hV₁_fin⟩
  let G3 : R2 × (R2 × R2) → ℂ := fun q ↦
    Complex.exp (-((⟪q.2.1, ξ' + q.1⟫_ℝ : ℂ) * Complex.I)) *
      Complex.exp (-((ε * ‖q.2.1‖ ^ 2 : ℝ) : ℂ)) *
      (Complex.exp (-((⟪q.2.2, ξ'' + φ q.1⟫_ℝ : ℂ) * Complex.I)) *
        Complex.exp (-((ε * ‖q.2.2‖ ^ 2 : ℝ) : ℂ)) *
        ((2 * π : ℂ) * gsGauss hε (-((y : ℂ) * Complex.I)) q.2.2))
  have hG3_meas : AEStronglyMeasurable G3 (μV₁.prod (volume.prod volume)) := by
    have hcont : ContinuousOn G3 (V₁ ×ˢ univ) := by
      have hφ_fst : ContinuousOn (fun q : R2 × (R2 × R2) ↦ φ q.1) (V₁ ×ˢ univ) :=
        hφ_cont.comp continuousOn_fst fun q hq ↦ hq.1
      have h1 : ContinuousOn (fun q : R2 × (R2 × R2) ↦
          Complex.exp (-((⟪q.2.1, ξ' + q.1⟫_ℝ : ℂ) * Complex.I)) *
            Complex.exp (-((ε * ‖q.2.1‖ ^ 2 : ℝ) : ℂ))) (V₁ ×ˢ univ) :=
        (by fun_prop : Continuous fun q : R2 × (R2 × R2) ↦ _).continuousOn
      have hq22 : ContinuousOn (fun q : R2 × (R2 × R2) ↦ q.2.2) (V₁ ×ˢ univ) :=
        (continuous_snd.comp continuous_snd).continuousOn
      have h2 : ContinuousOn (fun q : R2 × (R2 × R2) ↦
          Complex.exp (-((⟪q.2.2, ξ'' + φ q.1⟫_ℝ : ℂ) * Complex.I))) (V₁ ×ˢ univ) :=
        Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.comp_continuousOn
            (hq22.inner (continuousOn_const.add hφ_fst))).mul continuousOn_const).neg
      have h3a : ContinuousOn (fun q : R2 × (R2 × R2) ↦
          Complex.exp (-((ε * ‖q.2.2‖ ^ 2 : ℝ) : ℂ))) (V₁ ×ˢ univ) :=
        (by fun_prop : Continuous fun q : R2 × (R2 × R2) ↦
          Complex.exp (-((ε * ‖q.2.2‖ ^ 2 : ℝ) : ℂ))).continuousOn
      have h3b : ContinuousOn (fun q : R2 × (R2 × R2) ↦
          (2 * π : ℂ) * gsGauss hε (-((y : ℂ) * Complex.I)) q.2.2) (V₁ ×ˢ univ) := by
        have hc_gs := continuous_gsGauss hε (by simp : -1 < (-((y : ℂ) * Complex.I)).re)
        exact (continuous_const.mul
          (hc_gs.comp (continuous_snd.comp continuous_snd))).continuousOn
      exact h1.mul ((h2.mul h3a).mul h3b)
    have hrestr : ((volume : Measure R2).prod
          ((volume : Measure R2).prod (volume : Measure R2))).restrict
          (V₁ ×ˢ (univ : Set (R2 × R2))) =
        μV₁.prod ((volume : Measure R2).prod (volume : Measure R2)) := by
      simpa [μV₁] using
        (Measure.prod_restrict (μ := (volume : Measure R2))
          (ν := (volume.prod volume : Measure (R2 × R2))) V₁ univ).symm
    rw [← hrestr]
    exact hcont.aestronglyMeasurable (hV₁_meas.prod MeasurableSet.univ)
  obtain ⟨Cgs, ags, hCgs, hags, hgs_bd⟩ := exists_norm_gsGauss_strip_bound hε
  have hG3_int : Integrable G3 (μV₁.prod (volume.prod volume)) := by
    let g_x1 : 𝓢(R2, ℂ) := SchwartzMap.gaussian (V := R2) (b := (ε : ℂ)) (by simpa using hε)
    have h1_int : Integrable (fun x' : R2 ↦ Real.exp (-(ε * ‖x'‖ ^ 2))) volume :=
      integrable_cexp_neg_mul_sq_R2 hε
    have h2_int : Integrable (fun x'' : R2 ↦
        (1 + ‖x''‖) * Real.exp (-(ε * ‖x''‖ ^ 2))) volume := by
      have h0 := h1_int
      have h1 : Integrable (fun v : R2 ↦ ‖v‖ * Real.exp (-(ε * ‖v‖ ^ 2))) volume :=
        (g_x1.integrable_pow_mul volume 1).congr (Filter.Eventually.of_forall fun v ↦ by
          simp [g_x1, SchwartzMap.gaussian_apply, Complex.norm_exp, ← Complex.ofReal_pow])
      exact (h0.add h1).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.add_apply]; ring)
    have hprod_x : Integrable (fun p : R2 × R2 ↦
        Real.exp (-(ε * ‖p.1‖ ^ 2)) * ((1 + ‖p.2‖) * Real.exp (-(ε * ‖p.2‖ ^ 2))))
        (volume.prod volume) := h1_int.mul_prod h2_int
    let M_gs : ℝ := (2 * π) * Cgs * Real.exp (ags * |y|)
    have hdom : Integrable (fun q : R2 × (R2 × R2) ↦
        M_gs * (Real.exp (-(ε * ‖q.2.1‖ ^ 2)) *
          ((1 + ‖q.2.2‖) * Real.exp (-(ε * ‖q.2.2‖ ^ 2)))))
        (μV₁.prod (volume.prod volume)) :=
      (hprod_x.const_mul M_gs).comp_snd (μ := μV₁)
    refine hdom.mono' hG3_meas (Filter.Eventually.of_forall fun q ↦ ?_)
    have hgs := hgs_bd (-((y : ℂ) * Complex.I)) (by simp; norm_num) (by simp) q.2.2
    simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, abs_neg] at hgs
    have h2pi_norm : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    dsimp only [G3]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, h2pi_norm,
      show ‖Complex.exp (-((⟪q.2.1, ξ' + q.1⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
        rw [Complex.norm_exp]; simp,
      show ‖Complex.exp (-((⟪q.2.2, ξ'' + φ q.1⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
        rw [Complex.norm_exp]; simp,
      one_mul, one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    calc Real.exp (-(ε * ‖q.2.1‖ ^ 2)) *
          (Real.exp (-(ε * ‖q.2.2‖ ^ 2)) *
            (2 * π * ‖gsGauss hε (-((y : ℂ) * Complex.I)) q.2.2‖))
        ≤ Real.exp (-(ε * ‖q.2.1‖ ^ 2)) *
            (Real.exp (-(ε * ‖q.2.2‖ ^ 2)) *
              (2 * π * (Cgs * (1 + ‖q.2.2‖) * Real.exp (ags * |y|)))) :=
          by gcongr
      _ = M_gs * (Real.exp (-(ε * ‖q.2.1‖ ^ 2)) *
            ((1 + ‖q.2.2‖) * Real.exp (-(ε * ‖q.2.2‖ ^ 2)))) := by dsimp only [M_gs]; ring
  have hlhs_eq : (∫ p : R2 × R2,
      Complex.exp (-((⟪joinR2 p.1 p.2, ξ⟫_ℝ : ℂ) * Complex.I)) *
        restrictKernel φ α₁ α₂ c d a_exp ε hε (1 + Complex.I * (t : ℂ))
          (joinR2 p.1 p.2)) =
      ∫ q : R2 × (R2 × R2), G3 q ∂(μV₁.prod (volume.prod volume)) := by
    rw [MeasureTheory.integral_prod _ hG3_int, MeasureTheory.integral_integral_swap hG3_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have hsplit : Complex.exp (-((⟪joinR2 p.1 p.2, ξ⟫_ℝ : ℂ) * Complex.I)) *
        restrictKernel φ α₁ α₂ c d a_exp ε hε (1 + Complex.I * (t : ℂ)) (joinR2 p.1 p.2) =
        (Complex.exp (-((⟪joinR2 p.1 p.2, ξ⟫_ℝ : ℂ) * Complex.I)) *
          Complex.exp (-((ε * ‖joinR2 p.1 p.2‖ ^ 2 : ℝ) : ℂ)) *
          ((2 * π : ℂ) * gsGauss hε (-((y : ℂ) * Complex.I)) p.2)) *
          fourierMeasureUnnorm μ (joinR2 p.1 p.2) := by
      simp only [restrictKernel_def, hw_eq, sndR2_joinR2]; ring
    dsimp only
    rw [hsplit, fourierMeasureUnnorm_singularMeasure hα₁.ne' hφ_cont p.1 p.2,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [G3]
    have hnorm4 : ‖joinR2 p.1 p.2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := norm_sq_joinR2 p.1 p.2
    have hξ_eq : ξ = joinR2 ξ' ξ'' := (joinR2_fstR2_sndR2 ξ).symm
    have hinn : ⟪joinR2 p.1 p.2, ξ⟫_ℝ = ⟪p.1, ξ'⟫_ℝ + ⟪p.2, ξ''⟫_ℝ := by
      conv_lhs => rw [hξ_eq]
      exact inner_joinR2 p.1 p.2 ξ' ξ''
    rw [hnorm4, hinn, mul_add, Complex.ofReal_add, Complex.ofReal_add, add_mul, neg_add, neg_add,
      Complex.exp_add, Complex.exp_add]
    have hinn2 : Complex.exp (-(((⟪u, p.1⟫_ℝ + ⟪φ u, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-((⟪p.1, u⟫_ℝ : ℂ) * Complex.I)) *
          Complex.exp (-((⟪p.2, φ u⟫_ℝ : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_add, add_mul, neg_add, Complex.exp_add, real_inner_comm u p.1,
        real_inner_comm (φ u) p.2]
    rw [hinn2]
    have hexp_a : Complex.exp (-((⟪p.1, ξ'⟫_ℝ : ℂ) * Complex.I)) *
        Complex.exp (-((⟪p.1, u⟫_ℝ : ℂ) * Complex.I)) =
        Complex.exp (-((⟪p.1, ξ' + u⟫_ℝ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add, inner_add_right, Complex.ofReal_add]; congr 2; ring
    have hexp_b : Complex.exp (-((⟪p.2, ξ''⟫_ℝ : ℂ) * Complex.I)) *
        Complex.exp (-((⟪p.2, φ u⟫_ℝ : ℂ) * Complex.I)) =
        Complex.exp (-((⟪p.2, ξ'' + φ u⟫_ℝ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add, inner_add_right, Complex.ofReal_add]; congr 2; ring
    linear_combination
      (Complex.exp (-((ε * ‖p.1‖ ^ 2 : ℝ) : ℂ)) * Complex.exp (-((ε * ‖p.2‖ ^ 2 : ℝ) : ℂ)) *
        ((2 * π : ℂ) * gsGauss hε (-((y : ℂ) * Complex.I)) p.2)) *
        (Complex.exp (-((⟪p.2, ξ''⟫_ℝ : ℂ) * Complex.I)) *
          Complex.exp (-((⟪p.2, φ u⟫_ℝ : ℂ) * Complex.I)) * hexp_a +
         Complex.exp (-((⟪p.1, ξ' + u⟫_ℝ : ℂ) * Complex.I)) * hexp_b)
  rw [hlhs_eq, MeasureTheory.integral_prod _ hG3_int]
  have hinner_prod : ∀ u : R2, ∫ p : R2 × R2, G3 (u, p) =
      (((4 * π ^ 2 : ℝ) : ℂ) * gauss2D ε (ξ' + u)) *
        ((2 * π : ℂ) * fourierUnnorm (fun x'' : R2 ↦
          Complex.exp (-((ε * ‖x''‖ ^ 2 : ℝ) : ℂ)) *
            gsGauss hε (-((y : ℂ) * Complex.I)) x'') (ξ'' + φ u)) := by
    intro u
    let F1 : R2 → ℂ := fun x' ↦
      Complex.exp (-((⟪x', ξ' + u⟫_ℝ : ℂ) * Complex.I)) * Complex.exp (-((ε * ‖x'‖ ^ 2 : ℝ) : ℂ))
    let F2 : R2 → ℂ := fun x'' ↦
      (2 * π : ℂ) * (Complex.exp (-((⟪x'', ξ'' + φ u⟫_ℝ : ℂ) * Complex.I)) *
        (Complex.exp (-((ε * ‖x''‖ ^ 2 : ℝ) : ℂ)) * gsGauss hε (-((y : ℂ) * Complex.I)) x''))
    have hsplit : (fun p : R2 × R2 ↦ G3 (u, p)) = fun p : R2 × R2 ↦ F1 p.1 * F2 p.2 := by
      ext p; dsimp only [G3, F1, F2]; ring
    rw [hsplit, show (volume : Measure (R2 × R2)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod_mul F1 F2]
    dsimp only [F1, F2]
    rw [integral_cexp_neg_mul_sq_R2 hε (ξ' + u), integral_const_mul, ← fourierUnnorm_apply]
  have hinner_bd : ∀ u : R2, ‖∫ p : R2 × R2, G3 (u, p)‖ ≤
      (4 * π ^ 2) ^ 2 *
        ‖(2 : ℂ) ^ (-(2 + (y : ℂ) * Complex.I) / 2) /
          ((π : ℂ) * Complex.Gamma ((2 + (y : ℂ) * Complex.I) / 2))‖ *
        ‖gauss2D ε (ξ' + u)‖ := fun u ↦ by
    rw [hinner_prod u, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hbd2 := norm_fourierUnnorm_cexp_neg_mul_gsGauss_re_zero_le hε y (ξ'' + φ u)
    calc (4 * π ^ 2) * ‖gauss2D ε (ξ' + u)‖ *
          ‖(2 * π : ℂ) * fourierUnnorm (fun x'' : R2 ↦
            Complex.exp (-((ε * ‖x''‖ ^ 2 : ℝ) : ℂ)) *
              gsGauss hε (-((y : ℂ) * Complex.I)) x'') (ξ'' + φ u)‖
        ≤ (4 * π ^ 2) * ‖gauss2D ε (ξ' + u)‖ *
            ((4 * π ^ 2) *
              ‖(2 : ℂ) ^ (-(2 + (y : ℂ) * Complex.I) / 2) /
                ((π : ℂ) * Complex.Gamma ((2 + (y : ℂ) * Complex.I) / 2))‖) :=
          mul_le_mul_of_nonneg_left hbd2 (by positivity)
      _ = (4 * π ^ 2) ^ 2 *
            ‖(2 : ℂ) ^ (-(2 + (y : ℂ) * Complex.I) / 2) /
              ((π : ℂ) * Complex.Gamma ((2 + (y : ℂ) * Complex.I) / 2))‖ *
            ‖gauss2D ε (ξ' + u)‖ := by ring
  let M_fac : ℝ := (4 * π ^ 2) ^ 2 *
    ‖(2 : ℂ) ^ (-(2 + (y : ℂ) * Complex.I) / 2) /
      ((π : ℂ) * Complex.Gamma ((2 + (y : ℂ) * Complex.I) / 2))‖
  have hgauss_int : Integrable (fun u : R2 ↦ ‖gauss2D ε (ξ' + u)‖) μV₁ :=
    ((integrable_gauss2D hε).norm.comp_add_left ξ').integrableOn
  have hint_le : ‖∫ u : R2, (∫ p : R2 × R2, G3 (u, p)) ∂μV₁‖ ≤
      M_fac * ∫ u : R2, ‖gauss2D ε (ξ' + u)‖ ∂μV₁ := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.norm_integral_le_of_norm_le (hgauss_int.const_mul M_fac)
      (Filter.Eventually.of_forall hinner_bd)
  have hgauss_le1 : ∫ u : R2, ‖gauss2D ε (ξ' + u)‖ ∂μV₁ ≤ 1 := by
    calc ∫ u : R2, ‖gauss2D ε (ξ' + u)‖ ∂μV₁
        ≤ ∫ u : R2, ‖gauss2D ε (ξ' + u)‖ :=
          setIntegral_le_integral ((integrable_gauss2D hε).norm.comp_add_left ξ')
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ = 1 := by
          rw [integral_add_left_eq_self (fun u : R2 ↦ ‖gauss2D ε u‖) ξ',
            integral_norm_gauss2D hε]
  have hgam := hgam_right y
  have hy_abs : c₁' * |y| = c₁' * (2 + a_exp) * |t| := by
    dsimp only [y]; rw [abs_mul, abs_of_nonneg (by linarith)]; ring
  calc ‖∫ u : R2, (∫ p : R2 × R2, G3 (u, p)) ∂μV₁‖
      ≤ M_fac * 1 := hint_le.trans (mul_le_mul_of_nonneg_left hgauss_le1 (by positivity))
    _ = (4 * π ^ 2) ^ 2 *
          ‖(2 : ℂ) ^ (-(2 + (y : ℂ) * Complex.I) / 2) /
            ((π : ℂ) * Complex.Gamma ((2 + (y : ℂ) * Complex.I) / 2))‖ := by
        dsimp only [M_fac]; ring
    _ ≤ (4 * π ^ 2) ^ 2 * (B₁ * Real.exp (c₁' * |y|)) :=
        mul_le_mul_of_nonneg_left hgam (by positivity)
    _ = (4 * π ^ 2) ^ 2 * B₁ * Real.exp (c₁' * (2 + a_exp) * |t|) := by rw [hy_abs]; ring

end Papers.arxiv_2204_11347

end

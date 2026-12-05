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

public import Papers.arxiv_2204_11347.Defs
public import Papers.arxiv_2204_11347.FourierDecay

import PaperLib.Analysis.FourierRestriction.SteinTomasConv
import PaperLib.Analysis.Interpolation.SteinInterpolation
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2204_11347.GelfandShilov
import Papers.arxiv_2204_11347.GelfandShilovGaussian
import Papers.arxiv_2204_11347.RestrictionKernel
import Papers.arxiv_2204_11347.RestrictionNecessary
import Papers.arxiv_2204_11347.TypeSetConvexity
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Analytic Convolution Kernel and Critical Endpoint for $E_\mu$ (Section 4)

This module constructs the Gaussian-regularized analytic convolution kernel $S_{z,\varepsilon}$
interpolating between $L^1(\mathbb{R}^4) \to L^\infty(\mathbb{R}^4)$ and
$L^2(\mathbb{R}^4) \to L^2(\mathbb{R}^4)$ via Stein's complex interpolation theorem, and passes to
the $\varepsilon \to 0^+$ limit to establish the critical endpoint
$\left(\frac{1}{p_0}, 1 - \frac{1}{p_0}\right) \in E_\mu$ (`hasConvBound_critical`) for
Theorem 3 (`\ref{Type set thm}`) of Godoy and Rocha (`arXiv:2204.11347`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter Complex
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped Convolution ENNReal NNReal Topology InnerProductSpace SchwartzMap Real FourierTransform

/-! ### Analytic convolution kernel, strip integrability, and weak holomorphicity -/

private noncomputable def typeMap (a_exp : ℝ) (w : ℂ) : ℂ :=
  (2 : ℂ) - ((2 + a_exp : ℝ) : ℂ) * w

private lemma typeMap_re_bounds {a_exp : ℝ} (_ha0 : 0 ≤ a_exp) (ha1 : a_exp ≤ 1 / 3)
    {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    -1 / 3 ≤ (typeMap a_exp w).re ∧ (typeMap a_exp w).re ≤ 2 := by
  have hre : (typeMap a_exp w).re = 2 - (2 + a_exp) * w.re := by
    simp [typeMap, sub_re, re_ofNat, mul_re, ofReal_re, ofReal_im]
  rw [hre]
  have hw0 : 0 ≤ w.re := hw.1
  have hw1 : w.re ≤ 1 := hw.2
  constructor <;> nlinarith

private noncomputable def typeKernel (φ : R2 → R2) (α₁ α₂ c d a_exp ε : ℝ)
    (hε : 0 < ε) (w : ℂ) (x : R4) : ℂ :=
  ∫ u in sectorV1 α₁ α₂ c d,
    gauss2D ε (fstR2 x - u) *
      (Complex.exp (-((ε * ‖sndR2 x - φ u‖ ^ 2 : ℝ) : ℂ)) *
        gsGauss hε (typeMap a_exp w) (sndR2 x - φ u))

private lemma integrable_one_add_norm_cexp_neg_sq_R2 {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun v : R2 ↦ (1 + ‖v‖) * Real.exp (-(ε * ‖v‖ ^ 2))) volume := by
  let g : 𝓢(R2, ℂ) := SchwartzMap.gaussian (V := R2) (b := (ε : ℂ)) (by simpa using hε)
  have h0 : Integrable (fun v : R2 ↦ Real.exp (-(ε * ‖v‖ ^ 2))) volume :=
    integrable_cexp_neg_mul_sq_R2 hε
  have h1 : Integrable (fun v : R2 ↦ ‖v‖ * Real.exp (-(ε * ‖v‖ ^ 2))) volume :=
    (g.integrable_pow_mul volume 1).congr (Filter.Eventually.of_forall fun v ↦ by
      simp [g, SchwartzMap.gaussian_apply, Complex.norm_exp, ← Complex.ofReal_pow])
  exact (h0.add h1).congr (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.add_apply]; ring)

private lemma integrable_R4_real_iff_prod {F : R4 → ℝ} :
    Integrable F volume ↔
      Integrable (fun p : R2 × R2 ↦ F (joinR2 p.1 p.2)) (volume.prod volume) :=
  ⟨fun h ↦ Complex.reCLM.integrable_comp
      ((integrable_R4_iff_prod (F := fun x ↦ (F x : ℂ))).mp
        (Complex.ofRealCLM.integrable_comp h)),
   fun h ↦ Complex.reCLM.integrable_comp
      ((integrable_R4_iff_prod (F := fun x ↦ (F x : ℂ))).mpr
        (Complex.ofRealCLM.integrable_comp h))⟩

private lemma integral_gauss2D_mul_one_add_norm_cexp {ε : ℝ} (hε : 0 < ε) (u φu : R2) :
    ∫ x : R4, ‖gauss2D ε (fstR2 x - u)‖ *
        ((1 + ‖sndR2 x - φu‖) * Real.exp (-(ε * ‖sndR2 x - φu‖ ^ 2))) =
      ∫ v : R2, (1 + ‖v‖) * Real.exp (-(ε * ‖v‖ ^ 2)) := by
  let F_r : R4 → ℝ := fun x ↦ ‖gauss2D ε (fstR2 x - u)‖ *
    ((1 + ‖sndR2 x - φu‖) * Real.exp (-(ε * ‖sndR2 x - φu‖ ^ 2)))
  have h1_int : Integrable (fun v : R2 ↦ (1 + ‖v‖) * Real.exp (-(ε * ‖v‖ ^ 2))) volume :=
    integrable_one_add_norm_cexp_neg_sq_R2 hε
  have hFr_prod_int :
      Integrable (fun p : R2 × R2 ↦ F_r (joinR2 p.1 p.2)) (volume.prod volume) := by
    simpa [F_r] using ((integrable_gauss2D hε).norm.comp_sub_right u).mul_prod
      (h1_int.comp_sub_right φu)
  have hFr_int : Integrable (fun x : R4 ↦ (F_r x : ℂ)) volume :=
    integrable_R4_iff_prod.mpr (Complex.ofRealCLM.integrable_comp hFr_prod_int)
  have hprod := integral_R4_eq_prod (F := fun x : R4 ↦ (F_r x : ℂ))
  have hre : ∫ x : R4, F_r x = ∫ p : R2 × R2, F_r (joinR2 p.1 p.2) := by
    have h1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM hFr_int
    have h2 := ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (show Integrable (fun p : R2 × R2 ↦ (F_r (joinR2 p.1 p.2) : ℂ)) volume from
        Complex.ofRealCLM.integrable_comp hFr_prod_int)
    have h3 := (congrArg Complex.re hprod).trans (by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h2.symm)
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h1.trans h3
  have hsimp : (fun p : R2 × R2 ↦ F_r (joinR2 p.1 p.2)) =
      fun p : R2 × R2 ↦ ‖gauss2D ε (p.1 - u)‖ *
        ((1 + ‖p.2 - φu‖) * Real.exp (-(ε * ‖p.2 - φu‖ ^ 2))) := by
    ext p; simp [F_r]
  rw [hsimp, show (volume : Measure (R2 × R2)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod_mul (fun x' : R2 ↦ ‖gauss2D ε (x' - u)‖)
      (fun x'' : R2 ↦ (1 + ‖x'' - φu‖) * Real.exp (-(ε * ‖x'' - φu‖ ^ 2))),
    integral_sub_right_eq_self (fun v : R2 ↦ ‖gauss2D ε v‖) u,
    integral_norm_gauss2D hε, one_mul,
    integral_sub_right_eq_self (fun v : R2 ↦ (1 + ‖v‖) * Real.exp (-(ε * ‖v‖ ^ 2))) φu] at hre
  exact hre

private lemma continuousOn_phi_sectorV1 {φ : R2 → R2} {α₁ α₂ a b c d : ℝ}
    (hac : a < c) (hdb : d < b) (hH1 : HasHypH1 φ α₁ α₂ a b) :
    ContinuousOn φ (sectorV1 α₁ α₂ c d) := by
  have hV1_sub_V : sectorV1 α₁ α₂ c d ⊆ sectorV α₁ α₂ a b := by
    intro x hx
    rcases mem_sectorV1_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
    exact mem_sectorV_iff.mpr ⟨s, ⟨lt_trans hac hs.1, lt_trans hs.2 hdb⟩, t, ht.1, rfl⟩
  exact ((hasHypH1_iff φ α₁ α₂ a b).mp hH1).continuousOn.mono hV1_sub_V

private lemma aestronglyMeasurable_prod_restrict {β γ : Type*}
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    [SecondCountableTopology β] [SeminormedAddCommGroup γ] [SecondCountableTopology γ]
    {ν : Measure β} [SigmaFinite ν] {S : Set R2} (hS : MeasurableSet S)
    {F : R2 × β → γ} (hF : ContinuousOn F (S ×ˢ univ)) :
    AEStronglyMeasurable F ((volume.restrict S).prod ν) := by
  have hrestr : ((volume : Measure R2).prod ν).restrict (S ×ˢ (univ : Set β)) =
      (volume.restrict S).prod ν := by
    simpa using (Measure.prod_restrict (μ := (volume : Measure R2)) (ν := ν) S univ).symm
  rw [← hrestr]
  exact hF.aestronglyMeasurable (hS.prod MeasurableSet.univ)

private lemma volume_sectorV1_lt_top {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hac : a < c) (hdb : d < b) (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b) :
    volume (sectorV1 α₁ α₂ c d) < (∞ : ℝ≥0∞) := by
  obtain ⟨hα₁, hα₂, _, _, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have h :=
    (isFiniteMeasure_singularMeasure (φ := φ) (c := c) (d := d) hα₁ hα₂).measure_univ_lt_top
  have hjoin : ContinuousOn (fun u : R2 ↦ joinR2 u (φ u)) (sectorV1 α₁ α₂ c d) :=
    continuous_joinR2.comp_continuousOn
      (continuousOn_id.prodMk (continuousOn_phi_sectorV1 hac hdb hH1))
  rw [singularMeasure_def, singularMeasureU_def,
    Measure.map_apply_of_aemeasurable
      (hjoin.aemeasurable (isOpen_sectorV1 hα₁.ne').measurableSet) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ] at h
  exact h

private lemma integrable_typeKernel_base_prod {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ} (ε : ℝ)
    (hac : a < c) (hdb : d < b) (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hε : 0 < ε) :
    let V₁ : Set R2 := sectorV1 α₁ α₂ c d
    let μV₁ : Measure R2 := volume.restrict V₁
    Integrable (fun p : R2 × R4 ↦ ‖gauss2D ε (fstR2 p.2 - p.1)‖ *
      ((1 + ‖sndR2 p.2 - φ p.1‖) * Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2))))
      (μV₁.prod volume) := by
  obtain ⟨hα₁, _, _, _, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  let V₁ : Set R2 := sectorV1 α₁ α₂ c d
  let μV₁ : Measure R2 := volume.restrict V₁
  have hV₁_meas : MeasurableSet V₁ := (isOpen_sectorV1 hα₁.ne').measurableSet
  have : IsFiniteMeasure μV₁ := ⟨by simpa [μV₁, V₁] using volume_sectorV1_lt_top hac hdb hH1 hH2⟩
  let B : R2 × R4 → ℝ := fun p ↦ ‖gauss2D ε (fstR2 p.2 - p.1)‖ *
    ((1 + ‖sndR2 p.2 - φ p.1‖) * Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2)))
  have h1_int := integrable_one_add_norm_cexp_neg_sq_R2 hε
  have hB_meas : AEStronglyMeasurable B (μV₁.prod volume) := by
    have hcont : ContinuousOn B (V₁ ×ˢ univ) := by
      have hφ_fst : ContinuousOn (fun p : R2 × R4 ↦ φ p.1) (V₁ ×ˢ univ) :=
        (continuousOn_phi_sectorV1 hac hdb hH1).comp continuousOn_fst fun _ hp ↦ hp.1
      have hdiff : ContinuousOn (fun p : R2 × R4 ↦ sndR2 p.2 - φ p.1) (V₁ ×ˢ univ) :=
        (continuous_sndR2.comp continuous_snd).continuousOn.sub hφ_fst
      have h1 : ContinuousOn (fun p : R2 × R4 ↦ ‖gauss2D ε (fstR2 p.2 - p.1)‖) (V₁ ×ˢ univ) :=
        (((continuous_gauss2D ε).comp
          ((continuous_fstR2.comp continuous_snd).sub continuous_fst)).norm).continuousOn
      have h2 : ContinuousOn (fun p : R2 × R4 ↦ 1 + ‖sndR2 p.2 - φ p.1‖) (V₁ ×ˢ univ) :=
        continuousOn_const.add hdiff.norm
      have h3 : ContinuousOn
          (fun p : R2 × R4 ↦ Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2))) (V₁ ×ˢ univ) :=
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_norm.pow 2)).neg)).comp_continuousOn hdiff
      exact h1.mul (h2.mul h3)
    exact aestronglyMeasurable_prod_restrict hV₁_meas hcont
  rw [integrable_prod_iff hB_meas]
  have hrow : ∀ u : R2, Integrable (fun x : R4 ↦ B (u, x)) volume := fun u ↦
    integrable_R4_real_iff_prod.mpr (by
      simpa [B] using ((integrable_gauss2D hε).norm.comp_sub_right u).mul_prod
        (h1_int.comp_sub_right (φ u)))
  refine ⟨Filter.Eventually.of_forall hrow, ?_⟩
  let I_v : ℝ := ∫ v : R2, (1 + ‖v‖) * Real.exp (-(ε * ‖v‖ ^ 2))
  refine (integrable_const I_v).mono' hB_meas.norm.integral_prod_right'
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have heq : ∫ x : R4, ‖B (u, x)‖ = ∫ x : R4, B (u, x) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (by positivity) (Real.exp_pos _).le))
  rw [heq, integral_gauss2D_mul_one_add_norm_cexp hε u (φ u)]

private lemma integrable_typeKernel_prod {φ : R2 → R2} {α₁ α₂ m a b c d a_exp ε : ℝ}
    (hac : a < c) (hdb : d < b) (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hε : 0 < ε) (ha0 : 0 ≤ a_exp) (ha1 : a_exp ≤ 1 / 3)
    {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    let V₁ : Set R2 := sectorV1 α₁ α₂ c d
    let μV₁ : Measure R2 := volume.restrict V₁
    Integrable (fun p : R2 × R4 ↦
      gauss2D ε (fstR2 p.2 - p.1) *
        (Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) *
          gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1))) (μV₁.prod volume) := by
  obtain ⟨hα₁, _, _, _, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hφ_cont : ContinuousOn φ (sectorV1 α₁ α₂ c d) := continuousOn_phi_sectorV1 hac hdb hH1
  let V₁ : Set R2 := sectorV1 α₁ α₂ c d
  let μV₁ : Measure R2 := volume.restrict V₁
  have hV₁_meas : MeasurableSet V₁ := (isOpen_sectorV1 hα₁.ne').measurableSet
  have hre := typeMap_re_bounds ha0 ha1 hw
  obtain ⟨Cgs, ags, hCgs, _, hgs_bd⟩ := exists_norm_gsGauss_strip_bound hε
  have him : |(typeMap a_exp w).im| = (2 + a_exp) * |w.im| := by
    simp only [typeMap, sub_im, im_ofNat, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      zero_sub, abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + a_exp)]
  let H : R2 × R4 → ℂ := fun p ↦
    gauss2D ε (fstR2 p.2 - p.1) *
      (Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) *
        gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1))
  have hH_meas : AEStronglyMeasurable H (μV₁.prod volume) := by
    have hcont : ContinuousOn H (V₁ ×ˢ univ) := by
      have hφ_fst : ContinuousOn (fun p : R2 × R4 ↦ φ p.1) (V₁ ×ˢ univ) :=
        hφ_cont.comp continuousOn_fst fun _ hp ↦ hp.1
      have hdiff : ContinuousOn (fun p : R2 × R4 ↦ sndR2 p.2 - φ p.1) (V₁ ×ˢ univ) :=
        (continuous_sndR2.comp continuous_snd).continuousOn.sub hφ_fst
      have h1 : ContinuousOn (fun p : R2 × R4 ↦ gauss2D ε (fstR2 p.2 - p.1)) (V₁ ×ˢ univ) :=
        ((continuous_gauss2D ε).comp
          ((continuous_fstR2.comp continuous_snd).sub continuous_fst)).continuousOn
      have h2 : ContinuousOn (fun p : R2 × R4 ↦
          Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ))) (V₁ ×ˢ univ) :=
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_norm.pow 2))).neg).comp_continuousOn hdiff
      have h3 : ContinuousOn (fun p : R2 × R4 ↦
          gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1)) (V₁ ×ˢ univ) :=
        (continuous_gsGauss hε (by linarith [hre.1])).comp_continuousOn hdiff
      exact h1.mul (h2.mul h3)
    exact aestronglyMeasurable_prod_restrict hV₁_meas hcont
  have hbase := integrable_typeKernel_base_prod ε hac hdb hH1 hH2 hε
  refine (hbase.const_mul (Cgs * Real.exp (ags * (2 + a_exp) * |w.im|))).mono' hH_meas
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  have hgs := hgs_bd (typeMap a_exp w) (by linarith [hre.1]) (by linarith [hre.2])
    (sndR2 p.2 - φ p.1)
  rw [him, ← mul_assoc] at hgs
  calc ‖gauss2D ε (fstR2 p.2 - p.1)‖ * (Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2)) *
        ‖gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1)‖)
      ≤ ‖gauss2D ε (fstR2 p.2 - p.1)‖ * (Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2)) *
          (Cgs * (1 + ‖sndR2 p.2 - φ p.1‖) * Real.exp (ags * (2 + a_exp) * |w.im|))) := by
        gcongr
    _ = Cgs * Real.exp (ags * (2 + a_exp) * |w.im|) *
          (‖gauss2D ε (fstR2 p.2 - p.1)‖ * ((1 + ‖sndR2 p.2 - φ p.1‖) *
            Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2)))) := by ring

private lemma exists_strip_integrable_typeKernel {φ : R2 → R2} {α₁ α₂ m a b c d a_exp ε : ℝ}
    (hac : a < c) (hdb : d < b) (hH1 : HasHypH1 φ α₁ α₂ a b)
    (hH2 : HasHypH2 φ α₁ α₂ m a b) (hε : 0 < ε) (ha0 : 0 ≤ a_exp) (ha1 : a_exp ≤ 1 / 3) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ w ∈ verticalClosedStrip 0 1,
        Integrable (typeKernel φ α₁ α₂ c d a_exp ε hε w) volume ∧
          ∫ x : R4, ‖typeKernel φ α₁ α₂ c d a_exp ε hε w x‖ ≤ C * Real.exp (a * |w.im|) := by
  obtain ⟨Cgs, ags, hCgs, hags, hgs_bd⟩ := exists_norm_gsGauss_strip_bound hε
  let V₁ : Set R2 := sectorV1 α₁ α₂ c d
  let μV₁ : Measure R2 := volume.restrict V₁
  let I_v : ℝ := ∫ v : R2, (1 + ‖v‖) * Real.exp (-(ε * ‖v‖ ^ 2))
  have hIv_nn : 0 ≤ I_v := integral_nonneg fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  refine ⟨μV₁.real univ * Cgs * I_v, ags * (2 + a_exp), by positivity, by positivity,
    fun w hw ↦ ?_⟩
  have hre := typeMap_re_bounds ha0 ha1 hw
  have him : |(typeMap a_exp w).im| = (2 + a_exp) * |w.im| := by
    simp only [typeMap, sub_im, im_ofNat, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      zero_sub, abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + a_exp)]
  let H : R2 × R4 → ℂ := fun p ↦
    gauss2D ε (fstR2 p.2 - p.1) *
      (Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) *
        gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1))
  have hH_int : Integrable H (μV₁.prod volume) :=
    integrable_typeKernel_prod hac hdb hH1 hH2 hε ha0 ha1 hw
  have htk : typeKernel φ α₁ α₂ c d a_exp ε hε w = fun x ↦ ∫ u : R2, H (u, x) ∂μV₁ := rfl
  have hint : Integrable (typeKernel φ α₁ α₂ c d a_exp ε hε w) volume := by
    rw [htk]
    exact hH_int.integral_prod_right
  refine ⟨hint, ?_⟩
  have hnorm_swap : ∫ x : R4, ‖typeKernel φ α₁ α₂ c d a_exp ε hε w x‖ ≤
      ∫ u : R2, (∫ x : R4, ‖H (u, x)‖) ∂μV₁ := by
    calc ∫ x : R4, ‖typeKernel φ α₁ α₂ c d a_exp ε hε w x‖
        ≤ ∫ x : R4, ∫ u : R2, ‖H (u, x)‖ ∂μV₁ := by
          refine MeasureTheory.integral_mono hint.norm hH_int.norm.integral_prod_right fun x ↦ ?_
          rw [htk]
          exact MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ u : R2, (∫ x : R4, ‖H (u, x)‖) ∂μV₁ :=
          (MeasureTheory.integral_integral_swap (f := fun u x ↦ ‖H (u, x)‖) hH_int.norm).symm
  have hrow_int : ∀ u : R2, Integrable (fun x : R4 ↦ ‖gauss2D ε (fstR2 x - u)‖ *
      ((1 + ‖sndR2 x - φ u‖) * Real.exp (-(ε * ‖sndR2 x - φ u‖ ^ 2)))) volume := fun u ↦
    integrable_R4_real_iff_prod.mpr (by
      simpa using ((integrable_gauss2D hε).norm.comp_sub_right u).mul_prod
        ((integrable_one_add_norm_cexp_neg_sq_R2 hε).comp_sub_right (φ u)))
  have hrow_bd : ∀ u : R2,
      ∫ x : R4, ‖H (u, x)‖ ≤ Cgs * I_v * Real.exp (ags * (2 + a_exp) * |w.im|) := fun u ↦ by
    let M_w : ℝ := Cgs * Real.exp (ags * (2 + a_exp) * |w.im|)
    have hH_row_bd : ∀ x : R4, ‖H (u, x)‖ ≤ M_w * (‖gauss2D ε (fstR2 x - u)‖ *
        ((1 + ‖sndR2 x - φ u‖) * Real.exp (-(ε * ‖sndR2 x - φ u‖ ^ 2)))) := fun x ↦ by
      dsimp only [H]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      have hgs := hgs_bd (typeMap a_exp w) (by linarith [hre.1]) (by linarith [hre.2])
        (sndR2 x - φ u)
      rw [him, ← mul_assoc] at hgs
      calc ‖gauss2D ε (fstR2 x - u)‖ * (Real.exp (-(ε * ‖sndR2 x - φ u‖ ^ 2)) *
              ‖gsGauss hε (typeMap a_exp w) (sndR2 x - φ u)‖)
          ≤ ‖gauss2D ε (fstR2 x - u)‖ * (Real.exp (-(ε * ‖sndR2 x - φ u‖ ^ 2)) *
              (Cgs * (1 + ‖sndR2 x - φ u‖) * Real.exp (ags * (2 + a_exp) * |w.im|))) := by
            gcongr
        _ = M_w * (‖gauss2D ε (fstR2 x - u)‖ *
              ((1 + ‖sndR2 x - φ u‖) * Real.exp (-(ε * ‖sndR2 x - φ u‖ ^ 2)))) := by
            dsimp only [M_w]; ring
    have hH_row_int : Integrable (fun x : R4 ↦ ‖H (u, x)‖) volume := by
      have hcont : Continuous (fun x : R4 ↦ H (u, x)) := by
        have h1 : Continuous fun x : R4 ↦ gauss2D ε (fstR2 x - u) :=
          (continuous_gauss2D ε).comp (continuous_fstR2.sub continuous_const)
        have hdiff : Continuous fun x : R4 ↦ sndR2 x - φ u := continuous_sndR2.sub continuous_const
        have h2 : Continuous fun x : R4 ↦ Complex.exp (-((ε * ‖sndR2 x - φ u‖ ^ 2 : ℝ) : ℂ)) :=
          by fun_prop
        have h3 : Continuous fun x : R4 ↦ gsGauss hε (typeMap a_exp w) (sndR2 x - φ u) :=
          (continuous_gsGauss hε (by linarith [hre.1])).comp hdiff
        exact h1.mul (h2.mul h3)
      refine ((hrow_int u).const_mul M_w).mono' hcont.norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hH_row_bd x
    calc ∫ x : R4, ‖H (u, x)‖
        ≤ ∫ x : R4, M_w * (‖gauss2D ε (fstR2 x - u)‖ *
            ((1 + ‖sndR2 x - φ u‖) * Real.exp (-(ε * ‖sndR2 x - φ u‖ ^ 2)))) :=
          MeasureTheory.integral_mono hH_row_int ((hrow_int u).const_mul M_w) hH_row_bd
      _ = M_w * I_v := by
          rw [MeasureTheory.integral_const_mul, integral_gauss2D_mul_one_add_norm_cexp hε u (φ u)]
      _ = Cgs * I_v * Real.exp (ags * (2 + a_exp) * |w.im|) := by dsimp only [M_w]; ring
  have : IsFiniteMeasure μV₁ :=
    ⟨by simpa [μV₁, V₁] using volume_sectorV1_lt_top hac hdb hH1 hH2⟩
  exact hnorm_swap.trans ((MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall hrow_bd)).trans_eq (by
      rw [integral_const, smul_eq_mul]; ring))

private lemma continuousOn_and_differentiableOn_typeCLM
    {φ : R2 → R2} {α₁ α₂ m a b c d a_exp ε : ℝ} (hac : a < c) (hdb : d < b)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b) (hε : 0 < ε)
    (ha0 : 0 ≤ a_exp) (ha1 : a_exp ≤ 1 / 3)
    (T : ℂ → Lp ℂ 2 (volume : Measure R4) →L[ℂ] Lp ℂ 2 (volume : Measure R4))
    (hT : ∀ w (hw : w ∈ verticalClosedStrip 0 1),
      T w = Microlocal.convCLM (typeKernel φ α₁ α₂ c d a_exp ε hε w)
        ((exists_strip_integrable_typeKernel hac hdb hH1 hH2 hε ha0 ha1).choose_spec.choose_spec.2.2
          w hw).1)
    (f g : Lp ℂ 2 (volume : Measure R4)) :
    ContinuousOn (fun w ↦ ⟪g, T w f⟫_ℂ) (verticalClosedStrip 0 1) ∧
      DifferentiableOn ℂ (fun w ↦ ⟪g, T w f⟫_ℂ) (verticalStrip 0 1) := by
  obtain ⟨hα₁, _, _, _, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  let V₁ : Set R2 := sectorV1 α₁ α₂ c d
  let μV₁ : Measure R2 := volume.restrict V₁
  have : IsFiniteMeasure μV₁ := ⟨by simpa [μV₁, V₁] using volume_sectorV1_lt_top hac hdb hH1 hH2⟩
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
      ⟪g, T w f⟫_ℂ = ∫ p : R2 × R4,
        (gauss2D ε (fstR2 p.2 - p.1) *
          Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) * corr p.2) *
          gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1) ∂(μV₁.prod volume) := by
    intro w hw
    rw [hT w hw, Microlocal.inner_convCLM_eq_integral _ f g]
    let H : R2 × R4 → ℂ := fun p ↦
      gauss2D ε (fstR2 p.2 - p.1) *
        (Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) *
          gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1))
    have hH_int : Integrable H (μV₁.prod volume) :=
      integrable_typeKernel_prod hac hdb hH1 hH2 hε ha0 ha1 hw
    have hHc_meas : AEStronglyMeasurable (fun p : R2 × R4 ↦ H p * corr p.2)
        (μV₁.prod volume) :=
      hH_int.aestronglyMeasurable.mul hcorr_meas.comp_snd
    have hHc_int : Integrable (fun p : R2 × R4 ↦ H p * corr p.2) (μV₁.prod volume) :=
      (hH_int.norm.mul_const (‖g‖ * ‖f‖)).mono' hHc_meas (Filter.Eventually.of_forall fun p ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hcorr_bd p.2) (norm_nonneg _))
    calc ∫ t : R4, typeKernel φ α₁ α₂ c d a_exp ε hε w t * corr t
        = ∫ t : R4, (∫ u : R2, H (u, t) * corr t ∂μV₁) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          change (∫ u : R2, H (u, t) ∂μV₁) * corr t = _
          rw [← MeasureTheory.integral_mul_const]
      _ = ∫ p : R2 × R4, H p * corr p.2 ∂(μV₁.prod volume) := by
          rw [MeasureTheory.integral_prod _ hHc_int,
            MeasureTheory.integral_integral_swap (f := fun u t ↦ H (u, t) * corr t) hHc_int]
      _ = _ := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          dsimp only [H]; ring
  let base : R2 × R4 → ℝ := fun p ↦ ‖gauss2D ε (fstR2 p.2 - p.1)‖ *
    ((1 + ‖sndR2 p.2 - φ p.1‖) * Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2)))
  have hbase_int : Integrable base (μV₁.prod volume) :=
    integrable_typeKernel_base_prod ε hac hdb hH1 hH2 hε
  obtain ⟨Cgs, ags, _, _, hgs_bd⟩ := exists_norm_gsGauss_strip_bound hε
  have him_ball : ∀ {w₀ w : ℂ}, ‖w - w₀‖ < 1 → |w.im| ≤ |w₀.im| + 1 := by
    intro w₀ w h2
    have h1 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
    have h4 : |w.im| ≤ |w₀.im| + |w.im - w₀.im| := by
      have := abs_add_le w₀.im (w.im - w₀.im); rwa [add_sub_cancel] at this
    linarith
  have him_tm : ∀ w : ℂ, |(typeMap a_exp w).im| = (2 + a_exp) * |w.im| := fun w ↦ by
    simp only [typeMap, sub_im, im_ofNat, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      zero_sub, abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + a_exp)]
  have hprod_meas : ∀ w ∈ verticalClosedStrip 0 1, AEStronglyMeasurable
      (fun p : R2 × R4 ↦
        (gauss2D ε (fstR2 p.2 - p.1) *
          Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) * corr p.2) *
          gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1)) (μV₁.prod volume) := by
    intro w hw
    have hH_int := integrable_typeKernel_prod (φ := φ) (c := c) (d := d) hac hdb hH1 hH2 hε
      ha0 ha1 hw
    have hm := hH_int.aestronglyMeasurable.mul hcorr_meas.comp_snd
    refine hm.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.mul_apply]; ring
  constructor
  · intro w₀ hw₀
    let B : ℝ := (Cgs * Real.exp (ags * (2 + a_exp) * (|w₀.im| + 1))) * (‖g‖ * ‖f‖)
    have hlocal : ContinuousOn (fun w ↦ ∫ p : R2 × R4,
        (gauss2D ε (fstR2 p.2 - p.1) *
          Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) * corr p.2) *
          gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1) ∂(μV₁.prod volume))
        (verticalClosedStrip 0 1 ∩ Metric.ball w₀ 1) := by
      refine continuousOn_of_dominated (bound := fun p : R2 × R4 ↦ B * base p)
        (fun w hw ↦ hprod_meas w hw.1) ?_ (hbase_int.const_mul B) ?_
      · intro w hw
        refine Filter.Eventually.of_forall fun p ↦ ?_
        have him := him_ball (show ‖w - w₀‖ < 1 by
          simpa [Metric.mem_ball, dist_eq_norm] using hw.2)
        have hre := typeMap_re_bounds ha0 ha1 hw.1
        have hgs := hgs_bd (typeMap a_exp w) (by linarith [hre.1]) (by linarith [hre.2])
          (sndR2 p.2 - φ p.1)
        rw [him_tm] at hgs
        have hexp_le : Real.exp (ags * ((2 + a_exp) * |w.im|)) ≤
            Real.exp (ags * (2 + a_exp) * (|w₀.im| + 1)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left him (by positivity)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        calc ‖gauss2D ε (fstR2 p.2 - p.1)‖ * Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2)) *
              ‖corr p.2‖ * ‖gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1)‖
            ≤ ‖gauss2D ε (fstR2 p.2 - p.1)‖ * Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2)) *
                (‖g‖ * ‖f‖) * (Cgs * (1 + ‖sndR2 p.2 - φ p.1‖) *
                  Real.exp (ags * (2 + a_exp) * (|w₀.im| + 1))) := by
              gcongr
              · exact hcorr_bd p.2
              · exact hgs.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          _ = B * base p := by dsimp only [B, base]; ring
      · refine Filter.Eventually.of_forall fun p ↦ ?_
        have hgs_cont : ContinuousOn
            (fun w ↦ gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1))
            (verticalClosedStrip 0 1 ∩ Metric.ball w₀ 1) := by
          have hdiff : DifferentiableOn ℂ
              (fun w ↦ gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1))
              (verticalClosedStrip 0 1) := fun w hw ↦ by
            have hre := typeMap_re_bounds ha0 ha1 hw
            have hlin : DifferentiableAt ℂ (fun ζ : ℂ ↦ typeMap a_exp ζ) w :=
              (differentiableAt_const 2).sub (differentiableAt_id.const_mul _)
            exact ((differentiableOn_gsGauss hε (sndR2 p.2 - φ p.1) (typeMap a_exp w)
              (show -1 < (typeMap a_exp w).re by linarith [hre.1])).comp w
              hlin.differentiableWithinAt fun ζ hζ ↦
                show -1 < (typeMap a_exp ζ).re by
                  linarith [(typeMap_re_bounds ha0 ha1 hζ).1])
          exact hdiff.continuousOn.mono Set.inter_subset_left
        exact continuousOn_const.mul hgs_cont
    have h1 : ContinuousWithinAt (fun w ↦ ∫ p : R2 × R4,
        (gauss2D ε (fstR2 p.2 - p.1) *
          Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) * corr p.2) *
          gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1) ∂(μV₁.prod volume))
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
      typeMap_re_bounds ha0 ha1 (⟨hw₀.1.le, hw₀.2.le⟩ : w₀ ∈ verticalClosedStrip 0 1)
    obtain ⟨M_gs, hM_gs, hgs_deriv⟩ :=
      exists_hasDerivAt_gsGauss_bound hε (w₀ := typeMap a_exp w₀)
        (by linarith [hw₀_re.1]) (by linarith [hw₀_re.2])
    let F : ℂ → R2 × R4 → ℂ := fun w p ↦
      if w ∈ verticalClosedStrip 0 1 then
        (gauss2D ε (fstR2 p.2 - p.1) *
          Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) * corr p.2) *
          gsGauss hε (typeMap a_exp w) (sndR2 p.2 - φ p.1)
      else 0
    let F' : ℂ → R2 × R4 → ℂ := fun w p ↦
      (gauss2D ε (fstR2 p.2 - p.1) *
        Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) * corr p.2) *
        (-((2 + a_exp : ℝ) : ℂ) *
          deriv (fun ζ ↦ gsGauss hε ζ (sndR2 p.2 - φ p.1)) (typeMap a_exp w))
    have hF_deriv_ball : ∀ p : R2 × R4, ∀ w ∈ Metric.ball w₀ δ,
        HasDerivAt (fun ζ ↦ F ζ p) (F' w p) w := by
      intro p w hw
      have hw_ball24 :
          typeMap a_exp w ∈ Metric.ball (typeMap a_exp w₀) (1 / 24) := by
        rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
        have hsub : typeMap a_exp w - typeMap a_exp w₀ = -((2 + a_exp : ℝ) : ℂ) * (w - w₀) := by
          dsimp only [typeMap]; ring
        rw [hsub, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + a_exp)]
        have hlt : ‖w - w₀‖ < 1 / (24 * (2 + a_exp)) := hw.trans_le (min_le_right _ _)
        calc (2 + a_exp) * ‖w - w₀‖ < (2 + a_exp) * (1 / (24 * (2 + a_exp))) :=
              mul_lt_mul_of_pos_left hlt (by linarith)
          _ = 1 / 24 := by field_simp [(by linarith : 2 + a_exp ≠ 0)]
      have hlin : HasDerivAt (fun ζ : ℂ ↦ typeMap a_exp ζ) (-((2 + a_exp : ℝ) : ℂ)) w := by
        have h1 : HasDerivAt (fun ζ : ℂ ↦ ((2 + a_exp : ℝ) : ℂ) * ζ) ((2 + a_exp : ℝ) : ℂ) w := by
          simpa using (hasDerivAt_id w).const_mul ((2 + a_exp : ℝ) : ℂ)
        exact ((hasDerivAt_const w (2 : ℂ)).sub h1).congr_deriv (by ring)
      have hcomp := (hgs_deriv (sndR2 p.2 - φ p.1) (typeMap a_exp w) hw_ball24).1.comp w hlin
      have hmul := hcomp.const_mul
        (gauss2D ε (fstR2 p.2 - p.1) *
          Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) * corr p.2)
      have hderiv_eq : (gauss2D ε (fstR2 p.2 - p.1) *
            Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) * corr p.2) *
          (deriv (fun ζ ↦ gsGauss hε ζ (sndR2 p.2 - φ p.1)) (typeMap a_exp w) *
            -((2 + a_exp : ℝ) : ℂ)) = F' w p := by
        dsimp only [F']; ring
      rw [hderiv_eq] at hmul
      have hw_open : w ∈ verticalStrip 0 1 :=
        ((Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub) hw
      have hev : (fun ζ ↦ F ζ p) =ᶠ[𝓝 w] fun ζ ↦
          (gauss2D ε (fstR2 p.2 - p.1) *
            Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) * corr p.2) *
            gsGauss hε (typeMap a_exp ζ) (sndR2 p.2 - φ p.1) := by
        refine Filter.eventually_of_mem (hstrip_open.mem_nhds hw_open) fun ζ hζ ↦ ?_
        have hζc : ζ ∈ verticalClosedStrip 0 1 := ⟨hζ.1.le, hζ.2.le⟩
        simp only [F, hζc, ↓reduceIte]
      exact hmul.congr_of_eventuallyEq hev
    have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) (μV₁.prod volume) := fun w ↦ by
      by_cases hw : w ∈ verticalClosedStrip 0 1
      · refine (hprod_meas w hw).congr (Filter.Eventually.of_forall fun p ↦ ?_)
        simp [F, hw]
      · refine aestronglyMeasurable_zero.congr (Filter.Eventually.of_forall fun p ↦ ?_)
        simp [F, hw]
    have hFw0_int : Integrable (F w₀) (μV₁.prod volume) := by
      have hw₀c : w₀ ∈ verticalClosedStrip 0 1 := ⟨hw₀.1.le, hw₀.2.le⟩
      have hH_int := integrable_typeKernel_prod (φ := φ) (c := c) (d := d) hac hdb hH1 hH2 hε
        ha0 ha1 hw₀c
      refine (hH_int.norm.mul_const (‖g‖ * ‖f‖)).mono' (hF_meas w₀)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [F, hw₀c, ↓reduceIte]
      rw [show (gauss2D ε (fstR2 p.2 - p.1) *
            Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) * corr p.2) *
            gsGauss hε (typeMap a_exp w₀) (sndR2 p.2 - φ p.1) =
          (gauss2D ε (fstR2 p.2 - p.1) *
            (Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) *
              gsGauss hε (typeMap a_exp w₀) (sndR2 p.2 - φ p.1))) * corr p.2 by ring,
        norm_mul]
      exact mul_le_mul_of_nonneg_left (hcorr_bd p.2) (norm_nonneg _)
    have hF'_meas : AEStronglyMeasurable (F' w₀) (μV₁.prod volume) := by
      obtain ⟨N₀, _⟩ := exists_nat_gt (1 / δ)
      let seq : ℕ → R2 × R4 → ℂ := fun n p ↦
        (((n + N₀ + 1 : ℕ) : ℝ) : ℂ) *
          (F (w₀ + ((((n + N₀ + 1 : ℕ) : ℝ)⁻¹) : ℂ)) p - F w₀ p)
      have hseq_meas : ∀ n, AEStronglyMeasurable (seq n) (μV₁.prod volume) := fun n ↦
        ((hF_meas _).sub (hF_meas w₀)).const_mul _
      have htend : ∀ p : R2 × R4, Tendsto (fun n ↦ seq n p) atTop (𝓝 (F' w₀ p)) := fun p ↦ by
        have hd := (hF_deriv_ball p w₀ (Metric.mem_ball_self hδ)).tendsto_slope_zero
        have hinv_tend :
            Tendsto (fun n : ℕ ↦ ((((n + N₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
          · have hnat : Tendsto (fun n : ℕ ↦ ((n + N₀ + 1 : ℕ) : ℝ)) atTop atTop :=
              ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
                (tendsto_add_atTop_nat (N₀ + 1))).congr fun n ↦ by
                  dsimp only [Function.comp_apply]; rw [add_assoc]
            have h1 : Tendsto (fun n : ℕ ↦ ((n + N₀ + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp hnat
            have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
            rwa [Complex.ofReal_zero] at h2
          · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
        refine (hd.comp hinv_tend).congr fun n ↦ ?_
        dsimp only [seq, Function.comp_apply]
        rw [smul_eq_mul, Complex.ofReal_inv, inv_inv]
      exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Filter.Eventually.of_forall htend)
    let M_bd : ℝ := (2 + a_exp) * M_gs * (‖g‖ * ‖f‖)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μV₁.prod volume)
      (F := F) (F' := F') (x₀ := w₀) (s := Metric.ball w₀ δ)
      (bound := fun p : R2 × R4 ↦ M_bd * base p)
      (Metric.ball_mem_nhds w₀ hδ) (Filter.Eventually.of_forall hF_meas) hFw0_int hF'_meas
      (Filter.Eventually.of_forall fun p w hw ↦ by
        have hw_ball24 :
            typeMap a_exp w ∈ Metric.ball (typeMap a_exp w₀) (1 / 24) := by
          rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          have hsub : typeMap a_exp w - typeMap a_exp w₀ = -((2 + a_exp : ℝ) : ℂ) * (w - w₀) := by
            dsimp only [typeMap]; ring
          rw [hsub, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + a_exp)]
          have hlt : ‖w - w₀‖ < 1 / (24 * (2 + a_exp)) := hw.trans_le (min_le_right _ _)
          calc (2 + a_exp) * ‖w - w₀‖ < (2 + a_exp) * (1 / (24 * (2 + a_exp))) :=
                mul_lt_mul_of_pos_left hlt (by linarith)
            _ = 1 / 24 := by field_simp [(by linarith : 2 + a_exp ≠ 0)]
        have hgs_d := (hgs_deriv (sndR2 p.2 - φ p.1) (typeMap a_exp w) hw_ball24).2
        have h2a_norm : ‖-((2 + a_exp : ℝ) : ℂ)‖ = 2 + a_exp := by
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        dsimp only [F', base]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, h2a_norm, Complex.norm_exp, Complex.neg_re,
          Complex.ofReal_re]
        calc ‖gauss2D ε (fstR2 p.2 - p.1)‖ * Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2)) *
              ‖corr p.2‖ * ((2 + a_exp) *
                ‖deriv (fun ζ ↦ gsGauss hε ζ (sndR2 p.2 - φ p.1)) (typeMap a_exp w)‖)
            ≤ ‖gauss2D ε (fstR2 p.2 - p.1)‖ * Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2)) *
                (‖g‖ * ‖f‖) * ((2 + a_exp) * (M_gs * (1 + ‖sndR2 p.2 - φ p.1‖))) := by
              gcongr
              exact hcorr_bd p.2
          _ = M_bd * (‖gauss2D ε (fstR2 p.2 - p.1)‖ *
                ((1 + ‖sndR2 p.2 - φ p.1‖) * Real.exp (-(ε * ‖sndR2 p.2 - φ p.1‖ ^ 2)))) := by
              dsimp only [M_bd]; ring)
      (hbase_int.const_mul M_bd)
      (Filter.Eventually.of_forall fun p w hw ↦ hF_deriv_ball p w hw)
    exact (hderiv.2.differentiableAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hδ) fun w hw ↦ by
        have hwc := hball_closed hw
        rw [hinner_eq w hwc]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        simp [F, hwc])).differentiableWithinAt

/-! ### Boundary-line estimates (`L¹ → L^∞` on `Re(w) = 0`, `L² → L²` on `Re(w) = 1`) -/

private lemma norm_typeKernel_left_le {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hac : a < c) (hdb : d < b) (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b) :
    ∃ M₀ c₀ : ℝ, 0 ≤ M₀ ∧ 0 ≤ c₀ ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (t : ℝ) (x : R4),
        ‖typeKernel φ α₁ α₂ c d ((α₁ + α₂) / m) ε hε (Complex.I * (t : ℂ)) x‖ ≤
          M₀ * Real.exp (c₀ * |t|) := by
  obtain ⟨hα₁, hα₂, _, hm_le, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hm_pos : 0 < m := by linarith
  set a_exp : ℝ := (α₁ + α₂) / m
  have ha0 : 0 ≤ a_exp := (div_pos (add_pos hα₁ hα₂) hm_pos).le
  have ha1 : a_exp ≤ 1 / 3 := by
    dsimp [a_exp]; rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have hφ_cont : ContinuousOn φ (sectorV1 α₁ α₂ c d) := continuousOn_phi_sectorV1 hac hdb hH1
  obtain ⟨B₁, c₁', hB₁, hc₁', _, hgam_right⟩ := exists_exp_bound_gamma_right_line hα₁ hα₂ hm_le
  refine ⟨B₁, c₁' * (2 + a_exp), hB₁.le, by positivity, fun {ε} hε t x ↦ ?_⟩
  let y : ℝ := -(2 + a_exp) * t
  have htm_eq : typeMap a_exp (Complex.I * (t : ℂ)) = 2 + (y : ℂ) * Complex.I := by
    simp only [typeMap, y]; push_cast; ring
  have hgam := hgam_right y
  have hy_abs : c₁' * |y| = c₁' * (2 + a_exp) * |t| := by
    dsimp only [y]; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]; ring
  let M_t : ℝ := B₁ * Real.exp (c₁' * (2 + a_exp) * |t|)
  have hg_int : IntegrableOn (fun u : R2 ↦ ‖gauss2D ε (fstR2 x - u)‖)
      (sectorV1 α₁ α₂ c d) volume :=
    ((integrable_gauss2D hε).norm.comp_sub_left (fstR2 x)).integrableOn
  have hker_int : IntegrableOn (fun u : R2 ↦ ‖gauss2D ε (fstR2 x - u) *
      (Complex.exp (-((ε * ‖sndR2 x - φ u‖ ^ 2 : ℝ) : ℂ)) *
        gsGauss hε (typeMap a_exp (Complex.I * (t : ℂ))) (sndR2 x - φ u))‖)
      (sectorV1 α₁ α₂ c d) volume := by
    have hcont : ContinuousOn (fun u : R2 ↦ ‖gauss2D ε (fstR2 x - u) *
        (Complex.exp (-((ε * ‖sndR2 x - φ u‖ ^ 2 : ℝ) : ℂ)) *
          gsGauss hε (typeMap a_exp (Complex.I * (t : ℂ))) (sndR2 x - φ u))‖)
        (sectorV1 α₁ α₂ c d) := by
      have h1 : ContinuousOn (fun u : R2 ↦ gauss2D ε (fstR2 x - u)) (sectorV1 α₁ α₂ c d) :=
        ((continuous_gauss2D ε).comp (continuous_const.sub continuous_id)).continuousOn
      have hdiff : ContinuousOn (fun u : R2 ↦ sndR2 x - φ u) (sectorV1 α₁ α₂ c d) :=
        continuousOn_const.sub hφ_cont
      have h2 : ContinuousOn (fun u : R2 ↦
          Complex.exp (-((ε * ‖sndR2 x - φ u‖ ^ 2 : ℝ) : ℂ))) (sectorV1 α₁ α₂ c d) :=
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_norm.pow 2))).neg).comp_continuousOn hdiff
      have h3 : ContinuousOn (fun u : R2 ↦
          gsGauss hε (typeMap a_exp (Complex.I * (t : ℂ))) (sndR2 x - φ u))
          (sectorV1 α₁ α₂ c d) :=
        (continuous_gsGauss hε (by rw [htm_eq]; simp; norm_num)).comp_continuousOn hdiff
      exact (h1.mul (h2.mul h3)).norm
    refine (hg_int.const_mul M_t).mono'
      (hcont.aestronglyMeasurable (isOpen_sectorV1 hα₁.ne').measurableSet)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_re, htm_eq]
    have hexp1 : Real.exp (-(ε * ‖sndR2 x - φ u‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg _)))
    have hgs := (norm_gsGauss_re_two_le hε y (sndR2 x - φ u)).trans hgam
    rw [hy_abs] at hgs
    calc ‖gauss2D ε (fstR2 x - u)‖ *
          (Real.exp (-(ε * ‖sndR2 x - φ u‖ ^ 2)) *
            ‖gsGauss hε (2 + (y : ℂ) * Complex.I) (sndR2 x - φ u)‖)
        ≤ ‖gauss2D ε (fstR2 x - u)‖ * (1 * M_t) := by gcongr
      _ = M_t * ‖gauss2D ε (fstR2 x - u)‖ := by ring
  calc ‖typeKernel φ α₁ α₂ c d a_exp ε hε (Complex.I * (t : ℂ)) x‖
      ≤ ∫ u in sectorV1 α₁ α₂ c d, ‖gauss2D ε (fstR2 x - u) *
          (Complex.exp (-((ε * ‖sndR2 x - φ u‖ ^ 2 : ℝ) : ℂ)) *
            gsGauss hε (typeMap a_exp (Complex.I * (t : ℂ))) (sndR2 x - φ u))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in sectorV1 α₁ α₂ c d, M_t * ‖gauss2D ε (fstR2 x - u)‖ := by
        refine MeasureTheory.setIntegral_mono_on hker_int (hg_int.const_mul M_t)
          (isOpen_sectorV1 hα₁.ne').measurableSet fun u _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, htm_eq]
        have hexp1 : Real.exp (-(ε * ‖sndR2 x - φ u‖ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg _)))
        have hgs := (norm_gsGauss_re_two_le hε y (sndR2 x - φ u)).trans hgam
        rw [hy_abs] at hgs
        calc ‖gauss2D ε (fstR2 x - u)‖ *
              (Real.exp (-(ε * ‖sndR2 x - φ u‖ ^ 2)) *
                ‖gsGauss hε (2 + (y : ℂ) * Complex.I) (sndR2 x - φ u)‖)
            ≤ ‖gauss2D ε (fstR2 x - u)‖ * (1 * M_t) := by gcongr
          _ = M_t * ‖gauss2D ε (fstR2 x - u)‖ := by ring
    _ ≤ ∫ u : R2, M_t * ‖gauss2D ε (fstR2 x - u)‖ :=
        setIntegral_le_integral (((integrable_gauss2D hε).norm.comp_sub_left (fstR2 x)).const_mul
          M_t) (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (by dsimp [M_t]; positivity)
            (norm_nonneg _))
    _ = M_t := by
        rw [MeasureTheory.integral_const_mul,
          integral_sub_left_eq_self (fun v : R2 ↦ ‖gauss2D ε v‖) volume (fstR2 x),
          integral_norm_gauss2D hε, mul_one]

private lemma norm_fourier_typeKernel_right_le {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    {n₁ n₂ : ℕ} (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    (hdeg : HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂) (hH4 : HasHypH4 α₁ α₂ m n₁ n₂) :
    ∃ M₁ c₁ : ℝ, 0 ≤ M₁ ∧ 0 ≤ c₁ ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (t : ℝ) (η : R4),
        ‖𝓕 (typeKernel φ α₁ α₂ c d ((α₁ + α₂) / m) ε hε (1 + Complex.I * (t : ℂ))) η‖ ≤
          M₁ * Real.exp (c₁ * |t|) := by
  obtain ⟨hα₁, hα₂, _, hm_le, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  obtain ⟨hac, _, _, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  have hm_pos : 0 < m := by linarith
  set a_exp : ℝ := (α₁ + α₂) / m
  have ha0 : 0 < a_exp := div_pos (add_pos hα₁ hα₂) hm_pos
  have ha13 : a_exp ≤ 1 / 3 := by
    dsimp [a_exp]; rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have ha1 : a_exp < 1 := ha13.trans_lt (by norm_num)
  obtain ⟨Cμ, hCμ, hdecay⟩ :=
    exists_fourierMeasureUnnorm_singularMeasure_bound hH1 hH2 hH3 hdeg hH4
  obtain ⟨Ca, hCa, hft_gs_bd⟩ := exists_norm_fourierUnnorm_cexp_neg_mul_gsGauss_le ha0 ha1
  obtain ⟨B₀, c₀', hB₀, hc₀', _, hgam_left⟩ := exists_exp_bound_gamma_left_line hα₁ hα₂ hm_le
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  have hφ_cont : ContinuousOn φ (sectorV1 α₁ α₂ c d) := continuousOn_phi_sectorV1 hac hdb hH1
  let V₁ : Set R2 := sectorV1 α₁ α₂ c d
  let μV₁ : Measure R2 := volume.restrict V₁
  have : IsFiniteMeasure μV₁ := ⟨by simpa [μV₁, V₁] using volume_sectorV1_lt_top hac hdb hH1 hH2⟩
  let M₁ : ℝ := max (μ.real univ) Cμ * (1 + Ca) * B₀
  refine ⟨M₁, c₀' * (2 + a_exp), by positivity, by positivity, fun {ε} hε hε1 t η ↦ ?_⟩
  let y : ℝ := -(2 + a_exp) * t
  let z : ℂ := -((a_exp : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have htm_eq : typeMap a_exp (1 + Complex.I * (t : ℂ)) = z := by
    simp only [typeMap, z, y]; push_cast; ring
  have hw_mem : (1 + Complex.I * (t : ℂ)) ∈ verticalClosedStrip 0 1 := by
    simp [verticalClosedStrip]
  let ξ : R4 := (2 * π : ℝ) • η
  let ξ' : R2 := fstR2 ξ
  let ξ'' : R2 := sndR2 ξ
  have hfour_eq :
      𝓕 (typeKernel φ α₁ α₂ c d a_exp ε hε (1 + Complex.I * (t : ℂ))) η =
        fourierUnnorm (typeKernel φ α₁ α₂ c d a_exp ε hε (1 + Complex.I * (t : ℂ))) ξ := by
    rw [Real.fourier_eq, fourierUnnorm_apply]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [ξ]
    rw [Circle.smul_def, Real.fourierChar_apply, inner_smul_right, smul_eq_mul]
    congr 2; push_cast; ring
  let H : R2 × R4 → ℂ := fun p ↦
    gauss2D ε (fstR2 p.2 - p.1) *
      (Complex.exp (-((ε * ‖sndR2 p.2 - φ p.1‖ ^ 2 : ℝ) : ℂ)) *
        gsGauss hε z (sndR2 p.2 - φ p.1))
  have hH_int : Integrable H (μV₁.prod volume) := by
    simpa [H, htm_eq] using
      integrable_typeKernel_prod hac hdb hH1 hH2 hε ha0.le ha13 hw_mem
  let G : R2 × R4 → ℂ := fun p ↦ Complex.exp (-((⟪p.2, ξ⟫_ℝ : ℂ) * Complex.I)) * H p
  have hG_meas : AEStronglyMeasurable G (μV₁.prod volume) := by
    have hphase : Continuous (fun p : R2 × R4 ↦
        Complex.exp (-((⟪p.2, ξ⟫_ℝ : ℂ) * Complex.I))) := by fun_prop
    exact hphase.aestronglyMeasurable.mul hH_int.aestronglyMeasurable
  have hG_int : Integrable G (μV₁.prod volume) :=
    hH_int.norm.mono' hG_meas (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [G]
      rw [norm_mul, show ‖Complex.exp (-((⟪p.2, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
        rw [Complex.norm_exp]; simp, one_mul])
  let C_ξ : ℂ :=
    Complex.exp (-((ε * ‖ξ'‖ ^ 2 : ℝ) : ℂ)) *
      fourierUnnorm (fun w'' : R2 ↦ Complex.exp (-((ε * ‖w''‖ ^ 2 : ℝ) : ℂ)) *
        gsGauss hε z w'') ξ''
  have hinner_u : ∀ u : R2, ∫ x : R4, G (u, x) =
      Complex.exp (-(((⟪u, ξ'⟫_ℝ + ⟪φ u, ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I)) * C_ξ := fun u ↦ by
    rw [integral_R4_eq_prod]
    let F1 : R2 → ℂ := fun x' ↦
      Complex.exp (-((⟪x', ξ'⟫_ℝ : ℂ) * Complex.I)) * gauss2D ε (x' - u)
    let F2 : R2 → ℂ := fun x'' ↦
      Complex.exp (-((⟪x'', ξ''⟫_ℝ : ℂ) * Complex.I)) *
        (Complex.exp (-((ε * ‖x'' - φ u‖ ^ 2 : ℝ) : ℂ)) * gsGauss hε z (x'' - φ u))
    have hsplit : (fun p : R2 × R2 ↦ G (u, joinR2 p.1 p.2)) =
        fun p : R2 × R2 ↦ F1 p.1 * F2 p.2 := by
      ext p
      dsimp only [G, H, F1, F2]
      have hξ_eq : ξ = joinR2 ξ' ξ'' := (joinR2_fstR2_sndR2 ξ).symm
      have hinn : ⟪joinR2 p.1 p.2, ξ⟫_ℝ = ⟪p.1, ξ'⟫_ℝ + ⟪p.2, ξ''⟫_ℝ := by
        conv_lhs => rw [hξ_eq]
        exact inner_joinR2 p.1 p.2 ξ' ξ''
      rw [hinn, Complex.ofReal_add, add_mul, neg_add, Complex.exp_add,
        fstR2_joinR2, sndR2_joinR2]
      ring
    rw [hsplit, show (volume : Measure (R2 × R2)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod_mul F1 F2]
    have hI1 : ∫ x' : R2, F1 x' = Complex.exp (-((⟪u, ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((ε * ‖ξ'‖ ^ 2 : ℝ) : ℂ)) := by
      have heq := fourierUnnorm_gauss2D_sub hε u ξ'
      rw [fourierUnnorm_apply] at heq
      rw [real_inner_comm] at heq
      exact heq
    have hI2 : ∫ x'' : R2, F2 x'' =
        Complex.exp (-((⟪φ u, ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          fourierUnnorm (fun w'' : R2 ↦ Complex.exp (-((ε * ‖w''‖ ^ 2 : ℝ) : ℂ)) *
            gsGauss hε z w'') ξ'' := by
      dsimp only [F2]
      rw [← integral_add_right_eq_self (fun x'' : R2 ↦
        Complex.exp (-((⟪x'', ξ''⟫_ℝ : ℂ) * Complex.I)) *
          (Complex.exp (-((ε * ‖x'' - φ u‖ ^ 2 : ℝ) : ℂ)) * gsGauss hε z (x'' - φ u))) (φ u)]
      have heq : (fun w'' : R2 ↦ Complex.exp (-((⟪w'' + φ u, ξ''⟫_ℝ : ℂ) * Complex.I)) *
          (Complex.exp (-((ε * ‖w'' + φ u - φ u‖ ^ 2 : ℝ) : ℂ)) *
            gsGauss hε z (w'' + φ u - φ u))) =
          fun w'' : R2 ↦ Complex.exp (-((⟪φ u, ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-((⟪w'', ξ''⟫_ℝ : ℂ) * Complex.I)) *
              (Complex.exp (-((ε * ‖w''‖ ^ 2 : ℝ) : ℂ)) * gsGauss hε z w'')) := by
        ext w''
        rw [add_sub_cancel_right, inner_add_left, Complex.ofReal_add, add_mul, neg_add,
          Complex.exp_add, neg_mul]
        ring
      rw [heq, integral_const_mul, ← fourierUnnorm_apply]
    rw [hI1, hI2]
    have hadd : Complex.exp (-((⟪u, ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((⟪φ u, ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(((⟪u, ξ'⟫_ℝ + ⟪φ u, ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add, Complex.ofReal_add]; congr 2; ring
    dsimp only [C_ξ]
    linear_combination Complex.exp (-((ε * ‖ξ'‖ ^ 2 : ℝ) : ℂ)) *
      fourierUnnorm (fun w'' : R2 ↦ Complex.exp (-((ε * ‖w''‖ ^ 2 : ℝ) : ℂ)) *
        gsGauss hε z w'') ξ'' * hadd
  have hfourier_eq : 𝓕 (typeKernel φ α₁ α₂ c d a_exp ε hε (1 + Complex.I * (t : ℂ))) η =
      fourierMeasureUnnorm μ (joinR2 ξ' ξ'') * C_ξ := by
    rw [hfour_eq, fourierUnnorm_apply]
    have hpull : (fun x : R4 ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) *
        typeKernel φ α₁ α₂ c d a_exp ε hε (1 + Complex.I * (t : ℂ)) x) =
        fun x : R4 ↦ ∫ u : R2, G (u, x) ∂μV₁ := by
      ext x
      have htk : typeKernel φ α₁ α₂ c d a_exp ε hε (1 + Complex.I * (t : ℂ)) x =
          ∫ u : R2, H (u, x) ∂μV₁ := by
        simp only [typeKernel, htm_eq, H, V₁, μV₁]
      rw [htk, ← MeasureTheory.integral_const_mul]
    rw [hpull, ← MeasureTheory.integral_integral_swap (f := fun u x ↦ G (u, x)) hG_int]
    simp_rw [hinner_u]
    rw [MeasureTheory.integral_mul_const, fourierMeasureUnnorm_singularMeasure hα₁.ne' hφ_cont]
  rw [hfourier_eq, norm_mul]
  have hexp_xi : ‖Complex.exp (-((ε * ‖ξ'‖ ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg _)))
  have hC_bd : ‖C_ξ‖ ≤ ‖(2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2)‖ *
      (‖ξ''‖ ^ a_exp + Ca * ε ^ (a_exp / 2)) := by
    dsimp only [C_ξ]
    rw [norm_mul]
    calc ‖Complex.exp (-((ε * ‖ξ'‖ ^ 2 : ℝ) : ℂ))‖ *
          ‖fourierUnnorm (fun w'' ↦ Complex.exp (-((ε * ‖w''‖ ^ 2 : ℝ) : ℂ)) *
            gsGauss hε z w'') ξ''‖
        ≤ 1 * (‖(2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2)‖ *
            (‖ξ''‖ ^ a_exp + Ca * ε ^ (a_exp / 2))) :=
          mul_le_mul hexp_xi (hft_gs_bd hε y ξ'') (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsqrt_pow : ε ^ (a_exp / 2) = (Real.sqrt ε) ^ a_exp := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring
  have hsqrt_le1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hpow2 : ‖(2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2)‖ ≤
      ‖(2 : ℂ) ^ (z / 2 + 1) / Complex.Gamma (1 - z / 2)‖ := by
    have hpi : (2 : ℂ) ^ (z / 2 + 1) = (2 : ℂ) * (2 : ℂ) ^ (z / 2) := by
      rw [Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one, mul_comm]
    rw [hpi, mul_div_assoc, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    nlinarith [norm_nonneg ((2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2))]
  have hgam := (hpow2.trans (hgam_left y))
  have hy_abs : c₀' * |y| = c₀' * (2 + a_exp) * |t| := by
    dsimp only [y]; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]; ring
  rcases lt_or_ge ‖ξ''‖ (Real.sqrt ε) with hlt | hge
  · have hp1 : ‖ξ''‖ ^ a_exp ≤ ε ^ (a_exp / 2) := by
      rw [hsqrt_pow]; exact Real.rpow_le_rpow (norm_nonneg _) hlt.le ha0.le
    have hp2 : ε ^ (a_exp / 2) ≤ 1 := by
      rw [hsqrt_pow]; exact Real.rpow_le_one (Real.sqrt_nonneg _) hsqrt_le1 ha0.le
    have hC2 : ‖C_ξ‖ ≤ ‖(2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2)‖ * (1 + Ca) :=
      hC_bd.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hp2 hCa])
        (norm_nonneg _))
    have hmu_le : ‖fourierMeasureUnnorm μ (joinR2 ξ' ξ'')‖ ≤ max (μ.real univ) Cμ :=
      (norm_fourierMeasureUnnorm_le _).trans (le_max_left _ _)
    calc ‖fourierMeasureUnnorm μ (joinR2 ξ' ξ'')‖ * ‖C_ξ‖
        ≤ max (μ.real univ) Cμ *
            (‖(2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2)‖ * (1 + Ca)) :=
          mul_le_mul hmu_le hC2 (norm_nonneg _) (by positivity)
      _ ≤ max (μ.real univ) Cμ * (1 + Ca) * (B₀ * Real.exp (c₀' * |y|)) := by
          rw [mul_comm (‖_‖) (1 + Ca), ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hgam (by positivity)
      _ = M₁ * Real.exp (c₀' * (2 + a_exp) * |t|) := by rw [hy_abs]; dsimp only [M₁]; ring
  · have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hne0 : ξ'' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hsqrt_pos hge)
    have hμ_dec : ‖fourierMeasureUnnorm μ (joinR2 ξ' ξ'')‖ ≤ Cμ * ‖ξ''‖ ^ (-a_exp) := by
      refine (hdecay ξ' ξ'' hne0).trans_eq ?_
      congr 2; dsimp [a_exp]; ring
    have hp1 : ε ^ (a_exp / 2) ≤ ‖ξ''‖ ^ a_exp := by
      rw [hsqrt_pow]; exact Real.rpow_le_rpow hsqrt_pos.le hge ha0.le
    have hC2 : ‖C_ξ‖ ≤
        ‖(2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2)‖ * ((1 + Ca) * ‖ξ''‖ ^ a_exp) :=
      hC_bd.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hp1 hCa])
        (norm_nonneg _))
    have hcancel : ‖ξ''‖ ^ (-a_exp) * ‖ξ''‖ ^ a_exp = 1 := by
      rw [← Real.rpow_add (norm_pos_iff.mpr hne0), neg_add_cancel, Real.rpow_zero]
    calc ‖fourierMeasureUnnorm μ (joinR2 ξ' ξ'')‖ * ‖C_ξ‖
        ≤ (Cμ * ‖ξ''‖ ^ (-a_exp)) *
            (‖(2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2)‖ * ((1 + Ca) * ‖ξ''‖ ^ a_exp)) :=
          mul_le_mul hμ_dec hC2 (norm_nonneg _) (by positivity)
      _ = Cμ * (1 + Ca) * ‖(2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2)‖ *
            (‖ξ''‖ ^ (-a_exp) * ‖ξ''‖ ^ a_exp) := by ring
      _ ≤ max (μ.real univ) Cμ * (1 + Ca) * (B₀ * Real.exp (c₀' * |y|)) := by
          rw [hcancel, mul_one]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
            hgam (norm_nonneg _) (by positivity)
      _ = M₁ * Real.exp (c₀' * (2 + a_exp) * |t|) := by rw [hy_abs]; dsimp only [M₁]; ring

/-! ### Critical endpoint `(1/p₀, 1 - 1/p₀) ∈ E_μ` via Stein interpolation and `ε → 0⁺` limit -/

theorem hasConvBound_critical {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ} {n₁ n₂ : ℕ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    (hdeg : HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂) (hH4 : HasHypH4 α₁ α₂ m n₁ n₂) :
    HasConvBound (singularMeasure φ α₁ α₂ c d)
      (ENNReal.ofReal ((α₁ + α₂ + m) / (α₁ + α₂ + 2 * m)))⁻¹
      (ENNReal.ofReal (m / (α₁ + α₂ + 2 * m)))⁻¹ := by
  obtain ⟨hα₁, hα₂, _, hm_le, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  obtain ⟨hac, _, _, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  have hs_pos : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  have hm_pos : 0 < m := by linarith
  set a_exp : ℝ := (α₁ + α₂) / m
  have ha0 : 0 < a_exp := div_pos hs_pos hm_pos
  have ha13 : a_exp ≤ 1 / 3 := by
    dsimp [a_exp]; rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  let θ : ℝ := 2 / (2 + a_exp)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos two_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  let invPc : ℝ := (α₁ + α₂ + m) / (α₁ + α₂ + 2 * m)
  let invQc : ℝ := m / (α₁ + α₂ + 2 * m)
  have hinvPc_pos : 0 < invPc := by dsimp [invPc]; positivity
  have hinvQc_pos : 0 < invQc := by dsimp [invQc]; positivity
  let p_c : ℝ≥0∞ := (ENNReal.ofReal invPc)⁻¹
  let q_c : ℝ≥0∞ := (ENNReal.ofReal invQc)⁻¹
  have hp_c_ne_top : p_c ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hinvPc_pos).ne'
  have hq_c_ne_top : q_c ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hinvQc_pos).ne'
  have hp_inv :
      p_c⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [inv_inv, inv_one, mul_one,
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, one_div],
      ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (by linarith [hθ.2]) (by positivity)]
    congr 1
    dsimp only [invPc, θ, a_exp]
    field_simp [hm_pos.ne']
    ring
  have hq_inv :
      q_c⁻¹ = ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [inv_inv, ENNReal.inv_top, mul_zero, zero_add,
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, one_div],
      ← ENNReal.ofReal_mul hθ.1.le]
    congr 1
    dsimp only [invQc, θ, a_exp]
    field_simp [hm_pos.ne']
    ring
  obtain ⟨M₀, c₀, hM₀, hc₀, hleft_bd⟩ := norm_typeKernel_left_le hac hdb hH1 hH2
  obtain ⟨M₁, c₁, hM₁, hc₁, hright_bd⟩ :=
    norm_fourier_typeKernel_right_le hH1 hH2 hH3 hdeg hH4
  let M_end : ℝ :=
    (M₀ * TauCeti.steinDampFactor θ c₀) ^ (1 - θ) *
      (M₁ * TauCeti.steinDampFactor (1 - θ) c₁) ^ θ
  let M_pos : ℝ := max 1 M_end
  have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_left 1 M_end)
  have hθ_strip : (θ : ℂ) ∈ verticalClosedStrip 0 1 := ⟨by simp [hθ.1.le], by simp [hθ.2.le]⟩
  have htm_theta : typeMap a_exp θ = 0 := by
    dsimp only [typeMap, θ]
    have h2a : (2 + (a_exp : ℂ)) ≠ 0 := by
      have : ((2 + a_exp : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      simpa using this
    push_cast; field_simp [h2a]; ring
  have hdamped : ∀ {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (f : Lp ℂ 2 (volume : Measure R4)),
      eLpNorm (Microlocal.convCLM (typeKernel φ α₁ α₂ c d a_exp ε hε θ)
        ((exists_strip_integrable_typeKernel hac hdb hH1 hH2 hε ha0.le
          ha13).choose_spec.choose_spec.2.2 θ hθ_strip).1 f)
        q_c volume ≤ ENNReal.ofReal M_pos * eLpNorm f p_c volume := by
    intro ε hε hε1 f
    classical
    obtain ⟨C_st, a_st, hC_st, ha_st, hst_bd⟩ :=
      exists_strip_integrable_typeKernel (φ := φ) (α₁ := α₁) (α₂ := α₂) (m := m) (a := a)
        (b := b) (c := c) (d := d) (a_exp := a_exp) (ε := ε) hac hdb hH1 hH2 hε ha0.le ha13
    let T : ℂ → Lp ℂ 2 (volume : Measure R4) →L[ℂ] Lp ℂ 2 (volume : Measure R4) := fun w ↦
      if hw : w ∈ verticalClosedStrip 0 1 then
        Microlocal.convCLM (typeKernel φ α₁ α₂ c d a_exp ε hε w) (hst_bd w hw).1
      else 0
    have hT_eq : ∀ w (hw : w ∈ verticalClosedStrip 0 1), T w =
        Microlocal.convCLM (typeKernel φ α₁ α₂ c d a_exp ε hε w) (hst_bd w hw).1 :=
      fun w hw ↦ by simp only [T, hw, ↓reduceDIte]
    have hnorm_st : ∀ w ∈ verticalClosedStrip 0 1,
        ‖T w‖ ≤ C_st * Real.exp (a_st * |w.im|) := fun w hw ↦ by
      rw [hT_eq w hw]
      exact (Microlocal.norm_convCLM_le_integral_norm _ _).trans (hst_bd w hw).2
    have hT_eq' : ∀ w (hw : w ∈ verticalClosedStrip 0 1), T w =
        Microlocal.convCLM (typeKernel φ α₁ α₂ c d a_exp ε hε w)
          ((exists_strip_integrable_typeKernel hac hdb hH1 hH2 hε ha0.le
            ha13).choose_spec.choose_spec.2.2 w hw).1 := fun w hw ↦ by
      simp only [hT_eq w hw]
    have hstein := TauCeti.steinInterpolation_clm_eLpNorm_le_of_expBoundary T
      le_rfl one_le_two le_top one_le_two hθ hp_inv hq_inv hp_c_ne_top hq_c_ne_top
      (c₀ := c₀) (c₁ := c₁) hM₀ hM₁
      (fun u v ↦ (continuousOn_and_differentiableOn_typeCLM hac hdb hH1 hH2 hε ha0.le ha13 T
        hT_eq' u v).1)
      (fun u v ↦ (continuousOn_and_differentiableOn_typeCLM hac hdb hH1 hH2 hε ha0.le ha13 T
        hT_eq' u v).2)
      ⟨C_st, a_st, hC_st, ha_st, hnorm_st⟩
      (fun t u ↦ by
        have hw : Complex.I * (t : ℂ) ∈ verticalClosedStrip 0 1 := by simp [verticalClosedStrip]
        rw [hT_eq _ hw]
        exact Microlocal.eLpNorm_convCLM_top_le _ (fun x ↦ hleft_bd hε t x) u)
      (fun t u ↦ by
        have hw : 1 + Complex.I * (t : ℂ) ∈ verticalClosedStrip 0 1 := by
          simp [verticalClosedStrip]
        rw [hT_eq _ hw]
        have hop := Microlocal.norm_convCLM_le_of_fourier_le (hst_bd _ hw).1 (by positivity)
          (hright_bd hε hε1 t)
        have hnorm :=
          ((Microlocal.convCLM _ _).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right hop (norm_nonneg u))
        rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
          ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by simpa [Lp.norm_def] using hnorm))
      f
    rw [hT_eq _ hθ_strip] at hstein
    exact hstein.trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (le_max_right 1 M_end)) zero_le)
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  have hφ_cont : ContinuousOn φ (sectorV1 α₁ α₂ c d) := continuousOn_phi_sectorV1 hac hdb hH1
  let V₁ : Set R2 := sectorV1 α₁ α₂ c d
  let μV₁ : Measure R2 := volume.restrict V₁
  have : IsFiniteMeasure μV₁ := ⟨by simpa [μV₁, V₁] using volume_sectorV1_lt_top hac hdb hH1 hH2⟩
  refine (hasConvBound_iff μ p_c q_c).mpr ⟨M_pos, hM_pos, fun f ↦ ?_⟩
  let εn : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hεn_pos : ∀ n, 0 < εn n := fun n ↦ by dsimp [εn]; positivity
  have hεn_le : ∀ n, εn n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let Kn : ℕ → R4 → ℂ := fun n ↦ typeKernel φ α₁ α₂ c d a_exp (εn n) (hεn_pos n) θ
  have hKn_int : ∀ n, Integrable (Kn n) volume := fun n ↦
    ((exists_strip_integrable_typeKernel hac hdb hH1 hH2 (hεn_pos n) ha0.le
      ha13).choose_spec.choose_spec.2.2 θ hθ_strip).1
  obtain ⟨Bf, _, hBf⟩ := f.decay 0 0
  have hBf' : ∀ y : R4, ‖f y‖ ≤ Bf := fun y ↦ by simpa using hBf y
  have hG_bound : Integrable (fun q : R2 × (R2 × R2) ↦
      Bf * (‖gauss2D 1 q.2.1‖ * ‖gauss2D 1 q.2.2‖)) (μV₁.prod (volume.prod volume)) :=
    (((integrable_gauss2D one_pos).norm.mul_prod
      (integrable_gauss2D one_pos).norm).const_mul Bf).comp_snd (μ := μV₁)
  have hG_meas_fn : ∀ (x : R4) (r₁ r₂ : ℝ),
      AEStronglyMeasurable (fun q : R2 × (R2 × R2) ↦
        gauss2D 1 q.2.1 * gauss2D 1 q.2.2 * Complex.exp (-((r₁ * ‖q.2.2‖ ^ 2 : ℝ) : ℂ)) *
          f (x - joinR2 q.1 (φ q.1) - r₂ • joinR2 q.2.1 q.2.2))
        (μV₁.prod (volume.prod volume)) := fun x r₁ r₂ ↦ by
    have hcont : ContinuousOn (fun q : R2 × (R2 × R2) ↦
        gauss2D 1 q.2.1 * gauss2D 1 q.2.2 * Complex.exp (-((r₁ * ‖q.2.2‖ ^ 2 : ℝ) : ℂ)) *
          f (x - joinR2 q.1 (φ q.1) - r₂ • joinR2 q.2.1 q.2.2)) (V₁ ×ˢ univ) := by
      have h1 : ContinuousOn (fun q : R2 × (R2 × R2) ↦ gauss2D 1 q.2.1) (V₁ ×ˢ univ) :=
        ((continuous_gauss2D 1).comp (continuous_fst.comp continuous_snd)).continuousOn
      have h2 : ContinuousOn (fun q : R2 × (R2 × R2) ↦ gauss2D 1 q.2.2) (V₁ ×ˢ univ) :=
        ((continuous_gauss2D 1).comp (continuous_snd.comp continuous_snd)).continuousOn
      have h3 : ContinuousOn (fun q : R2 × (R2 × R2) ↦
          Complex.exp (-((r₁ * ‖q.2.2‖ ^ 2 : ℝ) : ℂ))) (V₁ ×ˢ univ) :=
        (by fun_prop : Continuous fun q : R2 × (R2 × R2) ↦
          Complex.exp (-((r₁ * ‖q.2.2‖ ^ 2 : ℝ) : ℂ))).continuousOn
      have hφ_fst : ContinuousOn (fun q : R2 × (R2 × R2) ↦ φ q.1) (V₁ ×ˢ univ) :=
        hφ_cont.comp continuousOn_fst fun _ hp ↦ hp.1
      have hjoin : ContinuousOn (fun q : R2 × (R2 × R2) ↦
          x - joinR2 q.1 (φ q.1) - r₂ • joinR2 q.2.1 q.2.2) (V₁ ×ˢ univ) :=
        (continuousOn_const.sub (continuous_joinR2.comp_continuousOn
          (continuousOn_fst.prodMk hφ_fst))).sub
          (((continuous_joinR2.comp ((continuous_fst.comp continuous_snd).prodMk
            (continuous_snd.comp continuous_snd))).const_smul r₂).continuousOn)
      exact ((h1.mul h2).mul h3).mul (f.continuous.comp_continuousOn hjoin)
    exact aestronglyMeasurable_prod_restrict (isOpen_sectorV1 hα₁.ne').measurableSet hcont
  have hG_dom_bd : ∀ (x : R4) {r₁ : ℝ}, 0 ≤ r₁ → ∀ (r₂ : ℝ) (q : R2 × (R2 × R2)),
      ‖gauss2D 1 q.2.1 * gauss2D 1 q.2.2 * Complex.exp (-((r₁ * ‖q.2.2‖ ^ 2 : ℝ) : ℂ)) *
          f (x - joinR2 q.1 (φ q.1) - r₂ • joinR2 q.2.1 q.2.2)‖ ≤
        Bf * (‖gauss2D 1 q.2.1‖ * ‖gauss2D 1 q.2.2‖) := fun x {r₁} hr₁ r₂ q ↦ by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    have hexp1 : Real.exp (-(r₁ * ‖q.2.2‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr₁ (sq_nonneg _)))
    calc ‖gauss2D 1 q.2.1‖ * ‖gauss2D 1 q.2.2‖ * Real.exp (-(r₁ * ‖q.2.2‖ ^ 2)) *
          ‖f (x - joinR2 q.1 (φ q.1) - r₂ • joinR2 q.2.1 q.2.2)‖
        ≤ ‖gauss2D 1 q.2.1‖ * ‖gauss2D 1 q.2.2‖ * 1 * Bf := by gcongr; exact hBf' _
      _ = Bf * (‖gauss2D 1 q.2.1‖ * ‖gauss2D 1 q.2.2‖) := by ring
  have hconv_eq : ∀ n x, (Kn n ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : R4 → ℂ)) x =
      ∫ q : R2 × (R2 × R2),
        gauss2D 1 q.2.1 * gauss2D 1 q.2.2 *
          Complex.exp (-(((εn n) ^ 2 * ‖q.2.2‖ ^ 2 : ℝ) : ℂ)) *
          f (x - joinR2 q.1 (φ q.1) - Real.sqrt (εn n) • joinR2 q.2.1 q.2.2)
        ∂(μV₁.prod (volume.prod volume)) := by
    intro n x
    let H_θ : R2 × R4 → ℂ := fun p ↦
      (gauss2D (εn n) (fstR2 (x - p.2) - p.1) *
        (Complex.exp (-((εn n * ‖sndR2 (x - p.2) - φ p.1‖ ^ 2 : ℝ) : ℂ)) *
          gauss2D (εn n) (sndR2 (x - p.2) - φ p.1))) * f p.2
    have hH_meas : AEStronglyMeasurable H_θ (μV₁.prod volume) := by
      have hcont : ContinuousOn H_θ (V₁ ×ˢ univ) := by
        have hφ_fst : ContinuousOn (fun p : R2 × R4 ↦ φ p.1) (V₁ ×ˢ univ) :=
          hφ_cont.comp continuousOn_fst fun _ hp ↦ hp.1
        have hdiff1 : ContinuousOn (fun p : R2 × R4 ↦ fstR2 (x - p.2) - p.1) (V₁ ×ˢ univ) :=
          ((continuous_fstR2.comp (continuous_const.sub continuous_snd)).sub
            continuous_fst).continuousOn
        have hdiff2 : ContinuousOn (fun p : R2 × R4 ↦ sndR2 (x - p.2) - φ p.1) (V₁ ×ˢ univ) :=
          (continuous_sndR2.comp (continuous_const.sub continuous_snd)).continuousOn.sub hφ_fst
        have h1 := (continuous_gauss2D (εn n)).comp_continuousOn hdiff1
        have h2 : ContinuousOn (fun p : R2 × R4 ↦
            Complex.exp (-((εn n * ‖sndR2 (x - p.2) - φ p.1‖ ^ 2 : ℝ) : ℂ))) (V₁ ×ˢ univ) :=
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_norm.pow 2))).neg).comp_continuousOn hdiff2
        have h3 := (continuous_gauss2D (εn n)).comp_continuousOn hdiff2
        exact (h1.mul (h2.mul h3)).mul (f.continuous.comp continuous_snd).continuousOn
      exact aestronglyMeasurable_prod_restrict (isOpen_sectorV1 hα₁.ne').measurableSet hcont
    have hH_int : Integrable H_θ (μV₁.prod volume) := by
      have hbase_x : Integrable (fun p : R2 × R4 ↦
          ‖gauss2D (εn n) (fstR2 (x - p.2) - p.1)‖ *
            ((1 + ‖sndR2 (x - p.2) - φ p.1‖) *
              Real.exp (-(εn n * ‖sndR2 (x - p.2) - φ p.1‖ ^ 2)))) (μV₁.prod volume) := by
        let e_x : R2 × R4 ≃ᵐ R2 × R4 :=
          (MeasurableEquiv.refl R2).prodCongr (MeasurableEquiv.subLeft x)
        have hmap : MeasurePreserving e_x (μV₁.prod volume) (μV₁.prod volume) :=
          (MeasurePreserving.id μV₁).prod (Measure.measurePreserving_sub_left volume x)
        exact (hmap.integrable_comp_emb e_x.measurableEmbedding).mpr
          (integrable_typeKernel_base_prod (φ := φ) (α₁ := α₁) (α₂ := α₂) (c := c) (d := d)
            (εn n) hac hdb hH1 hH2 (hεn_pos n))
      refine (hbase_x.const_mul (Bf * (1 / (4 * π * εn n)))).mono' hH_meas
        (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [H_θ]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      have hg_le : ‖gauss2D (εn n) (sndR2 (x - p.2) - φ p.1)‖ ≤ 1 / (4 * π * εn n) := by
        rw [norm_gauss2D (hεn_pos n)]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))))
      have h1_le : 1 ≤ 1 + ‖sndR2 (x - p.2) - φ p.1‖ := by
        linarith [norm_nonneg (sndR2 (x - p.2) - φ p.1)]
      calc ‖gauss2D (εn n) (fstR2 (x - p.2) - p.1)‖ *
            (Real.exp (-(εn n * ‖sndR2 (x - p.2) - φ p.1‖ ^ 2)) *
              ‖gauss2D (εn n) (sndR2 (x - p.2) - φ p.1)‖) * ‖f p.2‖
          ≤ ‖gauss2D (εn n) (fstR2 (x - p.2) - p.1)‖ *
              (Real.exp (-(εn n * ‖sndR2 (x - p.2) - φ p.1‖ ^ 2)) *
                ((1 + ‖sndR2 (x - p.2) - φ p.1‖) * (1 / (4 * π * εn n)))) * Bf := by
            gcongr
            · exact (mul_le_mul_of_nonneg_right h1_le (by positivity)).trans' (by linarith [hg_le])
            · exact hBf' p.2
        _ = Bf * (1 / (4 * π * εn n)) * (‖gauss2D (εn n) (fstR2 (x - p.2) - p.1)‖ *
              ((1 + ‖sndR2 (x - p.2) - φ p.1‖) *
                Real.exp (-(εn n * ‖sndR2 (x - p.2) - φ p.1‖ ^ 2)))) := by ring
    have hconv_swap : (Kn n ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : R4 → ℂ)) x =
        ∫ u : R2, (∫ y : R4, H_θ (u, y)) ∂μV₁ := by
      rw [convolution_def, ← integral_sub_left_eq_self
        (fun t : R4 ↦ ContinuousLinearMap.mul ℂ ℂ (Kn n t) (f (x - t))) volume x]
      have hsub_eq : (fun y : R4 ↦ ContinuousLinearMap.mul ℂ ℂ (Kn n (x - y)) (f (x - (x - y)))) =
          fun y : R4 ↦ ∫ u : R2, H_θ (u, y) ∂μV₁ := by
        ext y
        rw [sub_sub_cancel]
        simp only [ContinuousLinearMap.mul_apply', Kn, typeKernel, htm_theta, gsGauss_zero]
        rw [← MeasureTheory.integral_mul_const]
      rw [hsub_eq, ← MeasureTheory.integral_integral_swap (f := fun u y ↦ H_θ (u, y)) hH_int]
    let G_θ : R2 × (R2 × R2) → ℂ := fun q ↦
      gauss2D 1 q.2.1 * gauss2D 1 q.2.2 *
        Complex.exp (-(((εn n) ^ 2 * ‖q.2.2‖ ^ 2 : ℝ) : ℂ)) *
        f (x - joinR2 q.1 (φ q.1) - Real.sqrt (εn n) • joinR2 q.2.1 q.2.2)
    have hG_int : Integrable G_θ (μV₁.prod (volume.prod volume)) :=
      hG_bound.mono' (hG_meas_fn x ((εn n) ^ 2) (Real.sqrt (εn n)))
        (Filter.Eventually.of_forall (hG_dom_bd x (sq_nonneg _) (Real.sqrt (εn n))))
    have hinner_u : ∀ u : R2, ∫ y : R4, H_θ (u, y) =
        ∫ w : R2 × R2, G_θ (u, w) ∂(volume.prod volume) := by
      intro u
      have hshift : ∫ y : R4, H_θ (u, y) = ∫ v : R4,
          gauss2D (εn n) (fstR2 v) *
            (Complex.exp (-((εn n * ‖sndR2 v‖ ^ 2 : ℝ) : ℂ)) * gauss2D (εn n) (sndR2 v)) *
            f (x - joinR2 u (φ u) - v) := by
        rw [← integral_sub_left_eq_self (fun y : R4 ↦ H_θ (u, y)) volume (x - joinR2 u (φ u))]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
        have harg : x - (x - joinR2 u (φ u) - v) = joinR2 u (φ u) + v := by abel
        have hfst : fstR2 (joinR2 u (φ u) + v) - u = fstR2 v := by
          conv_lhs => rw [← joinR2_fstR2_sndR2 v]
          rw [← joinR2_add, fstR2_joinR2, add_sub_cancel_left]
        have hsnd : sndR2 (joinR2 u (φ u) + v) - φ u = sndR2 v := by
          conv_lhs => rw [← joinR2_fstR2_sndR2 v]
          rw [← joinR2_add, sndR2_joinR2, add_sub_cancel_left]
        dsimp only [H_θ]
        rw [harg, hfst, hsnd]
      let r : ℝ := Real.sqrt (εn n)
      have hr : 0 < r := Real.sqrt_pos.mpr (hεn_pos n)
      let e : R4 ≃ᵐ R4 :=
        { toFun := fun y ↦ r • y
          invFun := fun v ↦ r⁻¹ • v
          left_inv := fun y ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
          right_inv := fun v ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
          measurable_toFun := measurable_const_smul r
          measurable_invFun := measurable_const_smul r⁻¹ }
      have hmp : Measure.map e (volume : Measure R4) =
          ENNReal.ofReal ((εn n) ^ 2)⁻¹ • (volume : Measure R4) := by
        change Measure.map (r • ·) (volume : Measure R4) = _
        rw [Measure.map_addHaar_smul volume hr.ne', show Module.finrank ℝ R4 = 4 by simp,
          show |(r ^ 4)⁻¹| = ((εn n) ^ 2)⁻¹ by
            rw [abs_of_pos (inv_pos.mpr (pow_pos hr 4)),
              show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sq_sqrt (hεn_pos n).le]]
      have hmap := e.measurableEmbedding.integral_map (μ := (volume : Measure R4)) (fun v : R4 ↦
        gauss2D (εn n) (fstR2 v) *
          (Complex.exp (-((εn n * ‖sndR2 v‖ ^ 2 : ℝ) : ℂ)) * gauss2D (εn n) (sndR2 v)) *
          f (x - joinR2 u (φ u) - v))
      rw [hmp, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
        at hmap
      have heq_r4 : ∫ v : R4,
          gauss2D (εn n) (fstR2 v) *
            (Complex.exp (-((εn n * ‖sndR2 v‖ ^ 2 : ℝ) : ℂ)) * gauss2D (εn n) (sndR2 v)) *
            f (x - joinR2 u (φ u) - v) =
          (((εn n) ^ 2 : ℝ) : ℂ) * ∫ y : R4,
            gauss2D (εn n) (fstR2 (r • y)) *
              (Complex.exp (-((εn n * ‖sndR2 (r • y)‖ ^ 2 : ℝ) : ℂ)) *
                gauss2D (εn n) (sndR2 (r • y))) *
              f (x - joinR2 u (φ u) - r • y) := by
        apply mul_left_cancel₀
          (Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hεn_pos n).ne')))
        have h1 : ((((εn n) ^ 2)⁻¹ : ℝ) : ℂ) * ∫ v : R4,
            gauss2D (εn n) (fstR2 v) *
              (Complex.exp (-((εn n * ‖sndR2 v‖ ^ 2 : ℝ) : ℂ)) * gauss2D (εn n) (sndR2 v)) *
              f (x - joinR2 u (φ u) - v) =
            ∫ y : R4,
              gauss2D (εn n) (fstR2 (r • y)) *
                (Complex.exp (-((εn n * ‖sndR2 (r • y)‖ ^ 2 : ℝ) : ℂ)) *
                  gauss2D (εn n) (sndR2 (r • y))) *
                f (x - joinR2 u (φ u) - r • y) := by
          simpa [e] using hmap
        rw [h1, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 (hεn_pos n).ne'),
          Complex.ofReal_one, one_mul]
      rw [hshift, heq_r4, integral_R4_eq_prod, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only
      have hfst_sm : fstR2 (r • joinR2 w.1 w.2) = r • w.1 := by rw [smul_joinR2, fstR2_joinR2]
      have hsnd_sm : sndR2 (r • joinR2 w.1 w.2) = r • w.2 := by rw [smul_joinR2, sndR2_joinR2]
      have hg_sc : ∀ v : R2, ((εn n : ℝ) : ℂ) * gauss2D (εn n) (r • v) = gauss2D 1 v := fun v ↦ by
        rw [gauss2D_def, gauss2D_def, norm_smul, Real.norm_of_nonneg hr.le, mul_pow,
          Real.sq_sqrt (hεn_pos n).le]
        have h1 : ((εn n : ℝ) : ℂ) * ((1 / (4 * π * εn n) : ℝ) : ℂ) =
            ((1 / (4 * π * 1) : ℝ) : ℂ) := by
          push_cast; field_simp [(hεn_pos n).ne', Real.pi_ne_zero]
        have h2 : εn n * ‖v‖ ^ 2 / (4 * εn n) = ‖v‖ ^ 2 / (4 * 1) := by
          field_simp [(hεn_pos n).ne']
        rw [← mul_assoc, h1, h2]
      have hnorm2 : εn n * ‖r • w.2‖ ^ 2 = (εn n) ^ 2 * ‖w.2‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, Real.sq_sqrt (hεn_pos n).le]; ring
      rw [hfst_sm, hsnd_sm, hnorm2]
      dsimp only [G_θ]
      calc (((εn n) ^ 2 : ℝ) : ℂ) *
            (gauss2D (εn n) (r • w.1) *
              (Complex.exp (-(((εn n) ^ 2 * ‖w.2‖ ^ 2 : ℝ) : ℂ)) * gauss2D (εn n) (r • w.2)) *
              f (x - joinR2 u (φ u) - r • joinR2 w.1 w.2))
          = (((εn n : ℝ) : ℂ) * gauss2D (εn n) (r • w.1)) *
              (((εn n : ℝ) : ℂ) * gauss2D (εn n) (r • w.2)) *
              Complex.exp (-(((εn n) ^ 2 * ‖w.2‖ ^ 2 : ℝ) : ℂ)) *
              f (x - joinR2 u (φ u) - r • joinR2 w.1 w.2) := by push_cast; ring
        _ = gauss2D 1 w.1 * gauss2D 1 w.2 *
              Complex.exp (-(((εn n) ^ 2 * ‖w.2‖ ^ 2 : ℝ) : ℂ)) *
              f (x - joinR2 u (φ u) - r • joinR2 w.1 w.2) := by rw [hg_sc w.1, hg_sc w.2]
    rw [hconv_swap]
    simp_rw [hinner_u]
    exact (MeasureTheory.integral_prod G_θ hG_int).symm
  have hconv_tend : ∀ x : R4,
      Tendsto (fun n ↦ (Kn n ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : R4 → ℂ)) x) atTop
        (𝓝 (measureConvolution μ (fun y ↦ f y) x)) := fun x ↦ by
    simp_rw [hconv_eq]
    have hlim_eq : measureConvolution μ (fun y ↦ f y) x =
        ∫ q : R2 × (R2 × R2), gauss2D 1 q.2.1 * gauss2D 1 q.2.2 * f (x - joinR2 q.1 (φ q.1))
          ∂(μV₁.prod (volume.prod volume)) := by
      have hprod_int : Integrable (fun q : R2 × (R2 × R2) ↦
          gauss2D 1 q.2.1 * gauss2D 1 q.2.2 * f (x - joinR2 q.1 (φ q.1)))
          (μV₁.prod (volume.prod volume)) := by
        refine hG_bound.mono' ((hG_meas_fn x 0 0).congr (Filter.Eventually.of_forall fun q ↦ by
          simp)) (Filter.Eventually.of_forall fun q ↦ ?_)
        simpa using hG_dom_bd x le_rfl 0 q
      rw [MeasureTheory.integral_prod _ hprod_int, measureConvolution_apply]
      dsimp only [μ]
      rw [singularMeasure_def, integral_singularMeasureU (g := fun y : R4 ↦ f (x - y))
        (isOpen_sectorV1 hα₁.ne').measurableSet hφ_cont
        (f.continuous.comp (continuous_const.sub continuous_id :
          Continuous (fun y : R4 ↦ x - y))).aestronglyMeasurable]
      refine MeasureTheory.setIntegral_congr_fun (isOpen_sectorV1 hα₁.ne').measurableSet
        fun u _ ↦ ?_
      rw [MeasureTheory.integral_mul_const, show (volume.prod volume : Measure (R2 × R2)) =
          volume.prod volume from rfl,
        MeasureTheory.integral_prod_mul (gauss2D 1) (gauss2D 1),
        integral_gauss2D one_pos, mul_one, one_mul]
    rw [hlim_eq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (bound := fun q ↦
        Bf * (‖gauss2D 1 q.2.1‖ * ‖gauss2D 1 q.2.2‖))
      (fun n ↦ hG_meas_fn x ((εn n) ^ 2) (Real.sqrt (εn n))) hG_bound
      (fun n ↦ Filter.Eventually.of_forall (hG_dom_bd x (sq_nonneg _) (Real.sqrt (εn n))))
      (Filter.Eventually.of_forall fun q ↦ by
        have hε_tend : Tendsto εn atTop (𝓝 0) :=
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr fun _ ↦ rfl
        have hsq_tend : Tendsto (fun n : ℕ ↦ -((εn n) ^ 2 * ‖q.2.2‖ ^ 2)) atTop (𝓝 0) := by
          simpa using ((hε_tend.pow 2).mul_const (‖q.2.2‖ ^ 2)).neg
        have hexp_tend : Tendsto (fun n : ℕ ↦
            Complex.exp (-(((εn n) ^ 2 * ‖q.2.2‖ ^ 2 : ℝ) : ℂ))) atTop (𝓝 1) := by
          have hr : Tendsto (fun n : ℕ ↦ Real.exp (-((εn n) ^ 2 * ‖q.2.2‖ ^ 2))) atTop (𝓝 1) := by
            simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hsq_tend
          simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hr
        have hrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (εn n)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_tend
        have harg_tend : Tendsto (fun n : ℕ ↦
            x - joinR2 q.1 (φ q.1) - Real.sqrt (εn n) • joinR2 q.2.1 q.2.2) atTop
            (𝓝 (x - joinR2 q.1 (φ q.1))) := by
          have hsub : Tendsto (fun n : ℕ ↦
              x - joinR2 q.1 (φ q.1) - Real.sqrt (εn n) • joinR2 q.2.1 q.2.2) atTop
              (𝓝 (x - joinR2 q.1 (φ q.1) - (0 : ℝ) • joinR2 q.2.1 q.2.2)) :=
            tendsto_const_nhds.sub (hrt_tend.smul tendsto_const_nhds)
          simpa only [zero_smul, sub_zero] using hsub
        have hf_tend : Tendsto (fun n : ℕ ↦
            f (x - joinR2 q.1 (φ q.1) - Real.sqrt (εn n) • joinR2 q.2.1 q.2.2)) atTop
            (𝓝 (f (x - joinR2 q.1 (φ q.1)))) := (f.continuous.tendsto _).comp harg_tend
        simpa only [mul_one] using
          ((tendsto_const_nhds (x := gauss2D 1 q.2.1 * gauss2D 1 q.2.2)).mul hexp_tend).mul
            hf_tend)
  have hmeas_n : ∀ n, AEStronglyMeasurable
      (Kn n ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : R4 → ℂ)) volume := fun n ↦
    (hKn_int n).aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℂ ℂ)
      f.continuous.aestronglyMeasurable
  have hmeas_f : AEStronglyMeasurable (measureConvolution μ (fun x ↦ f x)) volume :=
    (integrable_measureConvolution_of_integrable f.continuous.stronglyMeasurable
      f.integrable).aestronglyMeasurable
  have hlim := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume) (p := q_c) hmeas_n
    (measureConvolution μ (fun x ↦ f x)) hmeas_f (Filter.Eventually.of_forall hconv_tend)
  refine hlim.trans (liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
    fun b hb ↦ ?_)
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ?_
  have hstep := hdamped (hεn_pos n) (hεn_le n) (f.toLp 2 volume)
  have hae : (Microlocal.convCLM (Kn n) (hKn_int n) (f.toLp 2 volume) : R4 → ℂ) =ᵐ[volume]
      (Kn n ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : R4 → ℂ)) := by
    filter_upwards [Microlocal.convCLM_apply_ae (Kn n) (hKn_int n) (f.toLp 2 volume)] with x hx
    rw [hx, Microlocal.convolution_congr_right_ae (f.coeFn_toLp 2 volume) x]
  have hae_f : ((f.toLp 2 volume : Lp ℂ 2 (volume : Measure R4)) : R4 → ℂ) =ᵐ[volume]
      (fun x ↦ f x) := f.coeFn_toLp 2 volume
  rw [eLpNorm_congr_ae hae, eLpNorm_congr_ae hae_f] at hstep
  exact hstep

end Papers.arxiv_2204_11347

end

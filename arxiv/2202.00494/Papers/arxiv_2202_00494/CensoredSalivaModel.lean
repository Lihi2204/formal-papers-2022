module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Prajakta Bedekar, Nora
   Pisanic, Yukari C. Manabe, David L. Thomas, Christopher D. Heaney, Anthony J. Kearsley,
   "Optimal Decision Theory for Diagnostic Testing: Minimizing Indeterminate Classes with
   Applications to Saliva-Based SARS-CoV-2 Antibody Assays", arXiv:2202.00494 (v1),
   https://arxiv.org/abs/2202.00494. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00494.Defs
public import Papers.arxiv_2202_00494.BinaryOptimality
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gamma
public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.Optimization.IntegerProgramming.Sos2.Repair
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.Trigonometric

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Censored Gaussian-Gamma Salivary SARS-CoV-2 Antibody Assay Model

Formalizes the log-bit coordinate transformation, 1D censored Gaussian likelihood and pushforward
measure, 2D Gaussian-Gamma joint assay model on interior and boundary strata, atomlessness,
optimal binary classification domains and local accuracy, and domain truncation/renormalization.

## Main declarations

- `bitTransform`: log-bit transform $\log_2(d + 2) - 1$, strictly monotone on $[0, \infty)$.
- `censoredMeasure1D`, `gaussianTailLeft`, `gaussianTailRight`, `censoredGaussianLikelihood`,
  `censoredSampleLikelihood`: 1D censored Gaussian model (using `Optimization.clampToInterval`).
- `sigmoidShape`, `censoredMeasure2D`, `jointInteriorPDF`, `jointLeftPDF`, `jointRightPDF`,
  `jointCensoredPDF`: 2D Gaussian-Gamma assay, atomlessness, `optBinaryPos`, `optLocalAccuracy`.
- `truncatedRenormDensity`, `measurable_truncatedRenormDensity`: domain truncation/renormalization
  on $\{(x, y) : 0 \le y \le 1\}$.

## Source correspondence

Section 4 (, line 243, Eqs. `\eqref{eq:formalPDF}`–(265)) and Appendix B
(Eqs. `\eqref{eq:Gaussianmodel}`–(556)) of `antibody_holdout_4_01.tex` (`arXiv:2202.00494v1`).

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_00494

section Helpers

private lemma isProbDensity_of_lintegral_ofReal_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hmeas : Measurable f) (hnn : ∀ r, 0 ≤ f r)
    (hlin : (∫⁻ r, ENNReal.ofReal (f r) ∂μ) = 1) : IsProbDensity μ f := by
  have hint : Integrable f μ := ⟨hmeas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), hlin]; exact ENNReal.one_lt_top⟩
  have heq := (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)).symm
  rw [hlin, ← ENNReal.ofReal_one] at heq
  exact isProbDensity_iff.mpr ⟨hmeas.aemeasurable, ae_of_all _ hnn, hint,
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp heq.symm⟩

private lemma Iic_union_Ioo_union_Ici (a b : ℝ) : Iic a ∪ Ioo a b ∪ Ici b = univ := by
  ext x; simp only [mem_union, mem_Iic, mem_Ioo, mem_Ici, mem_univ, iff_true]
  exact (le_or_gt x a).elim (Or.inl ∘ Or.inl) fun h ↦
    (lt_or_ge x b).elim (fun h2 ↦ Or.inl (Or.inr ⟨h, h2⟩)) Or.inr

private lemma disjoint_Iic_Ioo (a b : ℝ) : Disjoint (Iic a) (Ioo a b) :=
  disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [mem_Iic.mp hx1, hx2.1]

private lemma disjoint_Iic_union_Ioo_Ici {a b : ℝ} (hab : a < b) :
    Disjoint (Iic a ∪ Ioo a b) (Ici b) :=
  disjoint_left.mpr fun _ hx hxb ↦ hx.elim (fun h ↦ by linarith [mem_Iic.mp h, mem_Ici.mp hxb])
    fun h ↦ by linarith [h.2, mem_Ici.mp hxb]

end Helpers

section LogBitTransform

/-- Log-bit transform $d \mapsto \log_2(d + 2) - 1$ for nonnegative intensities. -/
noncomputable def bitTransform (d : ℝ) : ℝ := Real.logb 2 (d + 2) - 1

lemma bitTransform_def : bitTransform = fun d ↦ Real.logb 2 (d + 2) - 1 := (rfl)

@[simp] lemma bitTransform_apply (d : ℝ) : bitTransform d = Real.logb 2 (d + 2) - 1 := (rfl)

theorem bitTransform_zero : bitTransform 0 = 0 := by
  rw [bitTransform_apply, zero_add, Real.logb_self_eq_one one_lt_two, sub_self]

theorem strictMonoOn_bitTransform : StrictMonoOn bitTransform (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy; rw [bitTransform_apply, bitTransform_apply]
  exact sub_lt_sub_right (Real.logb_lt_logb one_lt_two (by linarith) (by linarith)) 1

theorem measurable_bitTransform : Measurable bitTransform := by
  rw [bitTransform_def]; simp only [Real.logb]
  exact ((Real.measurable_log.comp (measurable_id.add_const 2)).div_const _).sub_const 1

end LogBitTransform

section CensoredGaussian1D

private lemma measurable_clampToInterval (a b : ℝ) :
    Measurable (Optimization.clampToInterval a b) := by
  have h : Optimization.clampToInterval a b = fun x ↦ max a (min x b) :=
    funext (Optimization.clampToInterval_def a b)
  rw [h]
  exact measurable_const.max (measurable_id.min measurable_const)

/-- Reference measure $\lambda|_{(a, b)} + \delta_a + \delta_b$ for the 1D censored model. -/
noncomputable def censoredMeasure1D (a b : ℝ) : Measure ℝ :=
  volume.restrict (Ioo a b) + Measure.dirac a + Measure.dirac b

lemma censoredMeasure1D_def (a b : ℝ) :
    censoredMeasure1D a b = volume.restrict (Ioo a b) + Measure.dirac a + Measure.dirac b := (rfl)

private lemma setIntegral_gaussianPDFReal_pos (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0)
    {s : Set ℝ} (hs : volume s ≠ 0) : 0 < ∫ x in s, gaussianPDFReal μ σSq x := by
  have hsupp : Function.support (gaussianPDFReal μ σSq) = univ :=
    eq_univ_iff_forall.mpr fun x ↦ (gaussianPDFReal_pos μ σSq x hσ).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (gaussianPDFReal_nonneg μ σSq))
    (integrable_gaussianPDFReal μ σSq).integrableOn, hsupp, univ_inter]
  exact pos_iff_ne_zero.mpr hs

/-- Left censored Gaussian tail $\hat{P}_l = \int_{-\infty}^a \hat{P}_0(\chi)\,d\chi$. -/
noncomputable def gaussianTailLeft (μ : ℝ) (σSq : NNReal) (a : ℝ) : ℝ :=
  ∫ x in Iic a, gaussianPDFReal μ σSq x

lemma gaussianTailLeft_def (μ : ℝ) (σSq : NNReal) (a : ℝ) :
    gaussianTailLeft μ σSq a = ∫ x in Iic a, gaussianPDFReal μ σSq x := (rfl)

lemma gaussianTailLeft_nonneg (μ : ℝ) (σSq : NNReal) (a : ℝ) : 0 ≤ gaussianTailLeft μ σSq a :=
  gaussianTailLeft_def μ σSq a ▸
    setIntegral_nonneg measurableSet_Iic fun x _ ↦ gaussianPDFReal_nonneg μ σSq x

lemma gaussianTailLeft_pos (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0) (a : ℝ) :
    0 < gaussianTailLeft μ σSq a :=
  gaussianTailLeft_def μ σSq a ▸
    setIntegral_gaussianPDFReal_pos μ hσ (by rw [Real.volume_Iic]; exact ENNReal.top_ne_zero)

/-- Right censored Gaussian tail $\hat{P}_r = \int_b^{\infty} \hat{P}_0(\chi)\,d\chi$. -/
noncomputable def gaussianTailRight (μ : ℝ) (σSq : NNReal) (b : ℝ) : ℝ :=
  ∫ x in Ici b, gaussianPDFReal μ σSq x

lemma gaussianTailRight_def (μ : ℝ) (σSq : NNReal) (b : ℝ) :
    gaussianTailRight μ σSq b = ∫ x in Ici b, gaussianPDFReal μ σSq x := (rfl)

lemma gaussianTailRight_nonneg (μ : ℝ) (σSq : NNReal) (b : ℝ) :
    0 ≤ gaussianTailRight μ σSq b :=
  gaussianTailRight_def μ σSq b ▸
    setIntegral_nonneg measurableSet_Ici fun x _ ↦ gaussianPDFReal_nonneg μ σSq x

lemma gaussianTailRight_pos (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0) (b : ℝ) :
    0 < gaussianTailRight μ σSq b :=
  gaussianTailRight_def μ σSq b ▸
    setIntegral_gaussianPDFReal_pos μ hσ (by rw [Real.volume_Ici]; exact ENNReal.top_ne_zero)

/-- Censored 1D Gaussian likelihood $L(x)$ with boundary masses at $a$ and $b$. -/
noncomputable def censoredGaussianLikelihood (μ : ℝ) (σSq : NNReal) (a b x : ℝ) : ℝ :=
  if x ∈ Ioo a b then gaussianPDFReal μ σSq x
  else if x = a then gaussianTailLeft μ σSq a
  else if x = b then gaussianTailRight μ σSq b else 0

lemma censoredGaussianLikelihood_def (μ : ℝ) (σSq : NNReal) (a b : ℝ) :
    censoredGaussianLikelihood μ σSq a b = fun x ↦
      if x ∈ Ioo a b then gaussianPDFReal μ σSq x
      else if x = a then gaussianTailLeft μ σSq a
      else if x = b then gaussianTailRight μ σSq b else 0 := (rfl)

@[simp] lemma censoredGaussianLikelihood_apply (μ : ℝ) (σSq : NNReal) (a b x : ℝ) :
    censoredGaussianLikelihood μ σSq a b x =
      if x ∈ Ioo a b then gaussianPDFReal μ σSq x
      else if x = a then gaussianTailLeft μ σSq a
      else if x = b then gaussianTailRight μ σSq b else 0 := (rfl)

lemma censoredGaussianLikelihood_of_mem_Ioo (μ : ℝ) (σSq : NNReal) {a b x : ℝ}
    (hx : x ∈ Ioo a b) : censoredGaussianLikelihood μ σSq a b x = gaussianPDFReal μ σSq x := by
  simp [hx]

lemma censoredGaussianLikelihood_left (μ : ℝ) (σSq : NNReal) (a b : ℝ) :
    censoredGaussianLikelihood μ σSq a b a = gaussianTailLeft μ σSq a := by
  simp

lemma censoredGaussianLikelihood_right (μ : ℝ) (σSq : NNReal) {a b : ℝ} (hab : a ≠ b) :
    censoredGaussianLikelihood μ σSq a b b = gaussianTailRight μ σSq b := by
  simp [hab.symm]

lemma censoredGaussianLikelihood_outside (μ : ℝ) (σSq : NNReal) {a b x : ℝ}
    (hx : x ∉ Ioo a b) (hxa : x ≠ a) (hxb : x ≠ b) :
    censoredGaussianLikelihood μ σSq a b x = 0 := by
  simp [hx, hxa, hxb]

lemma censoredGaussianLikelihood_nonneg (μ : ℝ) (σSq : NNReal) (a b x : ℝ) :
    0 ≤ censoredGaussianLikelihood μ σSq a b x := by
  rw [censoredGaussianLikelihood_apply]
  split_ifs <;> first | exact le_rfl | exact gaussianPDFReal_nonneg _ _ _ |
    exact gaussianTailLeft_nonneg _ _ _ | exact gaussianTailRight_nonneg _ _ _

lemma measurable_censoredGaussianLikelihood (μ : ℝ) (σSq : NNReal) (a b : ℝ) :
    Measurable (censoredGaussianLikelihood μ σSq a b) :=
  censoredGaussianLikelihood_def μ σSq a b ▸
    Measurable.ite measurableSet_Ioo (measurable_gaussianPDFReal μ σSq)
      (Measurable.ite (measurableSet_singleton a) measurable_const
        (Measurable.ite (measurableSet_singleton b) measurable_const measurable_const))

/-- Censored 1D Gaussian sample likelihood $\mathcal{L}_{\mathrm{like}}(\mathbf{x}) =
\prod_{j=1}^n L(x_j)$. -/
noncomputable def censoredSampleLikelihood (μ : ℝ) (σSq : NNReal) (a b : ℝ) {n : ℕ}
    (xs : Fin n → ℝ) : ℝ :=
  ∏ j, censoredGaussianLikelihood μ σSq a b (xs j)

lemma censoredSampleLikelihood_def (μ : ℝ) (σSq : NNReal) (a b : ℝ) {n : ℕ} (xs : Fin n → ℝ) :
    censoredSampleLikelihood μ σSq a b xs = ∏ j, censoredGaussianLikelihood μ σSq a b (xs j) :=
  (rfl)

private lemma preimage_inter_eq_ite {f : ℝ → ℝ} {s t : Set ℝ} {c : ℝ} [Decidable (c ∈ s)]
    (h : ∀ x ∈ t, f x = c) : f ⁻¹' s ∩ t = if c ∈ s then t else ∅ := by
  ext x; by_cases hc : c ∈ s <;> simp only [hc, ↓reduceIte, mem_inter_iff, mem_preimage,
    mem_empty_iff_false, iff_false, not_and]
  · exact ⟨And.right, fun hx ↦ ⟨(h x hx).symm ▸ hc, hx⟩⟩
  · exact fun hm hx ↦ hc ((h x hx) ▸ hm)

private lemma lintegral_censoredGaussianLikelihood_set (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0)
    {a b : ℝ} (hab : a < b) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ x in s, ENNReal.ofReal (censoredGaussianLikelihood μ σSq a b x)
        ∂censoredMeasure1D a b) =
      (gaussianReal μ σSq).map (Optimization.clampToInterval a b) s := by
  classical
  have hm := (measurable_censoredGaussianLikelihood μ σSq a b).ennreal_ofReal.indicator hs
  have hg := measurable_clampToInterval a b
  have h1 : (∫⁻ x in s, ENNReal.ofReal (censoredGaussianLikelihood μ σSq a b x)
        ∂(volume.restrict (Ioo a b))) = gaussianReal μ σSq (s ∩ Ioo a b) := by
    rw [Measure.restrict_restrict hs, gaussianReal_apply _ hσ (s ∩ Ioo a b)]
    exact setLIntegral_congr_fun (hs.inter measurableSet_Ioo) fun x hx ↦ by
      rw [censoredGaussianLikelihood_of_mem_Ioo μ σSq hx.2, gaussianPDF_def]
  have hpt (c : ℝ) (s0 : Set ℝ)
      (hc : censoredGaussianLikelihood μ σSq a b c = ∫ x in s0, gaussianPDFReal μ σSq x) :
      (∫⁻ x in s, ENNReal.ofReal (censoredGaussianLikelihood μ σSq a b x) ∂Measure.dirac c) =
        if c ∈ s then gaussianReal μ σSq s0 else 0 := by
    rw [← lintegral_indicator hs, lintegral_dirac' _ hm, indicator_apply, hc,
      ← gaussianReal_apply_eq_integral μ hσ]
  have hi_oo : Optimization.clampToInterval a b ⁻¹' s ∩ Ioo a b = s ∩ Ioo a b := by
    ext x; exact and_congr_left fun hx ↦ by
      rw [mem_preimage, Optimization.clampToInterval_eq_self ⟨hx.1.le, hx.2.le⟩]
  have hi_ic := preimage_inter_eq_ite (f := Optimization.clampToInterval a b) (s := s)
    (t := Iic a) fun _ hx ↦ Optimization.clampToInterval_eq_left hab.le hx
  have hi_ci := preimage_inter_eq_ite (f := Optimization.clampToInterval a b) (s := s)
    (t := Ici b) fun _ hx ↦ Optimization.clampToInterval_eq_right hab.le hx
  have h_split : Optimization.clampToInterval a b ⁻¹' s =
      (Optimization.clampToInterval a b ⁻¹' s ∩ Iic a) ∪
      (Optimization.clampToInterval a b ⁻¹' s ∩ Ioo a b) ∪
      (Optimization.clampToInterval a b ⁻¹' s ∩ Ici b) := by
    simp only [← inter_union_distrib_left, Iic_union_Ioo_union_Ici, inter_univ]
  rw [censoredMeasure1D_def]; simp only [Measure.restrict_add, lintegral_add_measure]
  rw [h1, hpt a (Iic a) (censoredGaussianLikelihood_left μ σSq a b),
    hpt b (Ici b) (censoredGaussianLikelihood_right μ σSq hab.ne),
    Measure.map_apply hg hs, h_split,
    measure_union ((disjoint_Iic_union_Ioo_Ici hab).mono (union_subset
      (inter_subset_right.trans subset_union_left) (inter_subset_right.trans subset_union_right))
      inter_subset_right) ((hs.preimage hg).inter measurableSet_Ici),
    measure_union ((disjoint_Iic_Ioo a b).mono inter_subset_right inter_subset_right)
      ((hs.preimage hg).inter measurableSet_Ioo), hi_oo, hi_ic, hi_ci]
  split_ifs <;> simp [add_comm]

/-- For $a < b$ and $\sigma^2 \neq 0$, the censored 1D Gaussian likelihood is a probability
density with respect to `censoredMeasure1D a b`. -/
theorem isProbDensity_censoredGaussian (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0)
    {a b : ℝ} (hab : a < b) :
    IsProbDensity (censoredMeasure1D a b) (censoredGaussianLikelihood μ σSq a b) := by
  refine isProbDensity_of_lintegral_ofReal_eq_one
    (measurable_censoredGaussianLikelihood μ σSq a b)
    (censoredGaussianLikelihood_nonneg μ σSq a b) ?_
  simpa [Measure.restrict_univ,
    Measure.map_apply (measurable_clampToInterval a b) MeasurableSet.univ]
    using lintegral_censoredGaussianLikelihood_set μ hσ hab MeasurableSet.univ

/-- Pushing forward the unclipped Gaussian $\mathcal{N}(\mu, \sigma^2)$ along clamping onto
$[a, b]$ yields the positive measure with censored Gaussian likelihood. -/
theorem posMeasure_censoredGaussian_eq_map_clamp (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0)
    {a b : ℝ} (hab : a < b) :
    posMeasure (censoredMeasure1D a b) (censoredGaussianLikelihood μ σSq a b) =
      (gaussianReal μ σSq).map (Optimization.clampToInterval a b) := by
  ext s hs; rw [posMeasure_def, withDensity_apply _ hs]
  exact lintegral_censoredGaussianLikelihood_set μ hσ hab hs

end CensoredGaussian1D

section CensoredSaliva2D

/-- Sigmoidal shape $k(x) = \alpha_1^2 (\tanh(\alpha_2 (x - \alpha_3)) + 1) + \alpha_4^2$. -/
noncomputable def sigmoidShape (α₁ α₂ α₃ α₄ x : ℝ) : ℝ :=
  α₁ ^ 2 * (Real.tanh (α₂ * (x - α₃)) + 1) + α₄ ^ 2

lemma sigmoidShape_def (α₁ α₂ α₃ α₄ : ℝ) :
    sigmoidShape α₁ α₂ α₃ α₄ = fun x ↦ α₁ ^ 2 * (Real.tanh (α₂ * (x - α₃)) + 1) + α₄ ^ 2 :=
  (rfl)

@[simp] lemma sigmoidShape_apply (α₁ α₂ α₃ α₄ x : ℝ) :
    sigmoidShape α₁ α₂ α₃ α₄ x = α₁ ^ 2 * (Real.tanh (α₂ * (x - α₃)) + 1) + α₄ ^ 2 := (rfl)

theorem sigmoidShape_pos (α₁ α₂ α₃ : ℝ) {α₄ : ℝ} (hα₄ : α₄ ≠ 0) (x : ℝ) :
    0 < sigmoidShape α₁ α₂ α₃ α₄ x := by
  rw [sigmoidShape_apply]
  have ht : 0 ≤ Real.tanh (α₂ * (x - α₃)) + 1 := by
    linarith [Real.neg_one_lt_tanh (α₂ * (x - α₃))]
  linarith [mul_nonneg (sq_nonneg α₁) ht, sq_pos_of_ne_zero hα₄]

theorem continuous_sigmoidShape (α₁ α₂ α₃ α₄ : ℝ) : Continuous (sigmoidShape α₁ α₂ α₃ α₄) := by
  rw [sigmoidShape_def]; fun_prop

theorem measurable_sigmoidShape (α₁ α₂ α₃ α₄ : ℝ) : Measurable (sigmoidShape α₁ α₂ α₃ α₄) :=
  (continuous_sigmoidShape α₁ α₂ α₃ α₄).measurable

/-- Reference measure on $\mathbb{R}^2$ supporting the 2D censored assay density and its
left/right boundary strata $\{a\} \times (0, \infty)$ and $\{b\} \times (0, \infty)$. -/
noncomputable def censoredMeasure2D (a b : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (Ioo a b ×ˢ Ioi 0) +
    (volume.restrict (Ioi (0 : ℝ))).map (fun y ↦ (a, y)) +
    (volume.restrict (Ioi (0 : ℝ))).map (fun y ↦ (b, y))

lemma censoredMeasure2D_def (a b : ℝ) :
    censoredMeasure2D a b = volume.restrict (Ioo a b ×ˢ Ioi 0) +
      (volume.restrict (Ioi (0 : ℝ))).map (fun y ↦ (a, y)) +
      (volume.restrict (Ioi (0 : ℝ))).map (fun y ↦ (b, y)) := (rfl)

theorem sigmaFinite_censoredMeasure2D (a b : ℝ) : SigmaFinite (censoredMeasure2D a b) := by
  refine ⟨⟨⟨fun n ↦ Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n, fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · have hmap (c : ℝ) : ((volume.restrict (Ioi (0 : ℝ))).map (fun y ↦ (c, y)))
        (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) < ∞ := by
      rw [Measure.map_apply (measurable_const.prodMk measurable_id')
        (measurableSet_Icc.prod measurableSet_Icc)]
      exact (measure_mono fun _ hy ↦ (mem_prod.mp (mem_preimage.mp hy)).2).trans_lt
        ((Measure.restrict_apply_le _ _).trans_lt (Real.volume_Icc ▸ ENNReal.ofReal_lt_top))
    have hvol : (volume.restrict (Ioo a b ×ˢ Ioi (0 : ℝ)))
        (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) < ∞ :=
      (Measure.restrict_apply_le _ _).trans_lt (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    rw [censoredMeasure2D_def, add_apply, add_apply]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hvol, hmap a⟩, hmap b⟩
  · ext ⟨x, y⟩; simp only [mem_iUnion, mem_prod, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (max |x| |y|)
    exact ⟨n, abs_le.mp ((le_max_left _ _).trans hn), abs_le.mp ((le_max_right _ _).trans hn)⟩

theorem nullSingletonClass_censoredMeasure2D (a b : ℝ) :
    NullSingletonClass (censoredMeasure2D a b) := by
  refine ⟨fun p ↦ ?_⟩
  have hmap (c : ℝ) : ((volume.restrict (Ioi (0 : ℝ))).map (fun y ↦ (c, y))) {p} = 0 := by
    rw [Measure.map_apply (measurable_const.prodMk measurable_id') (measurableSet_singleton p)]
    exact measure_mono_null (fun _ hy ↦ mem_singleton_iff.mpr (congrArg Prod.snd hy))
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton p.2)) zero_le)
  have hvol : (volume : Measure (ℝ × ℝ)) {p} = 0 := by
    rw [← Prod.eta p, ← Set.singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod,
      measure_singleton, zero_mul]
  rw [censoredMeasure2D_def, add_apply, add_apply, hmap a, hmap b, add_zero, add_zero]
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hvol) zero_le

theorem isAtomless_censoredMeasure2D (a b : ℝ) : IsAtomless (censoredMeasure2D a b) := by
  have := sigmaFinite_censoredMeasure2D a b
  exact isAtomless_iff_nullSingletonClass.mpr (nullSingletonClass_censoredMeasure2D a b)

/-- Interior 2D Gaussian-Gamma density $\mathcal{P}_0(x, y)$ (Eq. 256). -/
noncomputable def jointInteriorPDF (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ x y : ℝ) : ℝ :=
  gaussianPDFReal μ σSq x * gammaPDFReal (sigmoidShape α₁ α₂ α₃ α₄ x) (1 / θ) y

lemma jointInteriorPDF_def (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ : ℝ) :
    jointInteriorPDF μ σSq θ α₁ α₂ α₃ α₄ = fun x y ↦
      gaussianPDFReal μ σSq x * gammaPDFReal (sigmoidShape α₁ α₂ α₃ α₄ x) (1 / θ) y := (rfl)

@[simp] lemma jointInteriorPDF_apply (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ x y : ℝ) :
    jointInteriorPDF μ σSq θ α₁ α₂ α₃ α₄ x y =
      gaussianPDFReal μ σSq x * gammaPDFReal (sigmoidShape α₁ α₂ α₃ α₄ x) (1 / θ) y := (rfl)

/-- Left boundary density $\mathcal{P}_l(y)$ on the stratum $x = a$ (Eq. 262). -/
noncomputable def jointLeftPDF (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ a y : ℝ) : ℝ :=
  gaussianTailLeft μ σSq a * gammaPDFReal (sigmoidShape α₁ α₂ α₃ α₄ a) (1 / θ) y

lemma jointLeftPDF_def (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ a : ℝ) :
    jointLeftPDF μ σSq θ α₁ α₂ α₃ α₄ a = fun y ↦
      gaussianTailLeft μ σSq a * gammaPDFReal (sigmoidShape α₁ α₂ α₃ α₄ a) (1 / θ) y := (rfl)

@[simp] lemma jointLeftPDF_apply (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ a y : ℝ) :
    jointLeftPDF μ σSq θ α₁ α₂ α₃ α₄ a y =
      gaussianTailLeft μ σSq a * gammaPDFReal (sigmoidShape α₁ α₂ α₃ α₄ a) (1 / θ) y := (rfl)

/-- Right boundary density $\mathcal{P}_r(y)$ on the stratum $x = b$ (Eq. 263). -/
noncomputable def jointRightPDF (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ b y : ℝ) : ℝ :=
  gaussianTailRight μ σSq b * gammaPDFReal (sigmoidShape α₁ α₂ α₃ α₄ b) (1 / θ) y

lemma jointRightPDF_def (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ b : ℝ) :
    jointRightPDF μ σSq θ α₁ α₂ α₃ α₄ b = fun y ↦
      gaussianTailRight μ σSq b * gammaPDFReal (sigmoidShape α₁ α₂ α₃ α₄ b) (1 / θ) y := (rfl)

@[simp] lemma jointRightPDF_apply (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ b y : ℝ) :
    jointRightPDF μ σSq θ α₁ α₂ α₃ α₄ b y =
      gaussianTailRight μ σSq b * gammaPDFReal (sigmoidShape α₁ α₂ α₃ α₄ b) (1 / θ) y := (rfl)

/-- Censored 2D Gaussian-Gamma density with respect to `censoredMeasure2D a b`, supported on
$(a, b) \times (0, \infty)$, $\{a\} \times (0, \infty)$, and $\{b\} \times (0, \infty)$. -/
noncomputable def jointCensoredPDF (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ a b : ℝ)
    (r : ℝ × ℝ) : ℝ :=
  if r ∈ Ioo a b ×ˢ Ioi 0 then jointInteriorPDF μ σSq θ α₁ α₂ α₃ α₄ r.1 r.2
  else if r ∈ ({a} : Set ℝ) ×ˢ Ioi 0 then jointLeftPDF μ σSq θ α₁ α₂ α₃ α₄ a r.2
  else if r ∈ ({b} : Set ℝ) ×ˢ Ioi 0 then jointRightPDF μ σSq θ α₁ α₂ α₃ α₄ b r.2 else 0

lemma jointCensoredPDF_def (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ a b : ℝ) :
    jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b = fun r ↦
      if r ∈ Ioo a b ×ˢ Ioi 0 then jointInteriorPDF μ σSq θ α₁ α₂ α₃ α₄ r.1 r.2
      else if r ∈ ({a} : Set ℝ) ×ˢ Ioi 0 then jointLeftPDF μ σSq θ α₁ α₂ α₃ α₄ a r.2
      else if r ∈ ({b} : Set ℝ) ×ˢ Ioi 0 then jointRightPDF μ σSq θ α₁ α₂ α₃ α₄ b r.2 else 0 :=
  (rfl)

@[simp] lemma jointCensoredPDF_apply (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ a b : ℝ)
    (r : ℝ × ℝ) : jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r =
      if r ∈ Ioo a b ×ˢ Ioi 0 then jointInteriorPDF μ σSq θ α₁ α₂ α₃ α₄ r.1 r.2
      else if r ∈ ({a} : Set ℝ) ×ˢ Ioi 0 then jointLeftPDF μ σSq θ α₁ α₂ α₃ α₄ a r.2
      else if r ∈ ({b} : Set ℝ) ×ˢ Ioi 0 then jointRightPDF μ σSq θ α₁ α₂ α₃ α₄ b r.2 else 0 :=
  (rfl)

lemma jointCensoredPDF_interior {μ : ℝ} {σSq : NNReal} {θ α₁ α₂ α₃ α₄ a b : ℝ} {r : ℝ × ℝ}
    (hr : r ∈ Ioo a b ×ˢ Ioi 0) :
    jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r =
      jointInteriorPDF μ σSq θ α₁ α₂ α₃ α₄ r.1 r.2 := by
  simp [hr]

lemma jointCensoredPDF_left {μ : ℝ} {σSq : NNReal} {θ α₁ α₂ α₃ α₄ a b : ℝ} {r : ℝ × ℝ}
    (hr : r ∈ ({a} : Set ℝ) ×ˢ Ioi 0) :
    jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r =
      jointLeftPDF μ σSq θ α₁ α₂ α₃ α₄ a r.2 := by
  rw [jointCensoredPDF_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [mem_singleton_iff.mp hr.1,
    h.1.1], ite_eq_left_iff.mpr fun h ↦ (h hr).elim]

lemma jointCensoredPDF_right {μ : ℝ} {σSq : NNReal} {θ α₁ α₂ α₃ α₄ a b : ℝ} (hab : a < b)
    {r : ℝ × ℝ} (hr : r ∈ ({b} : Set ℝ) ×ˢ Ioi 0) :
    jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r =
      jointRightPDF μ σSq θ α₁ α₂ α₃ α₄ b r.2 := by
  rw [jointCensoredPDF_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [mem_singleton_iff.mp hr.1,
    h.1.2], ite_eq_right_iff.mpr fun h ↦ (hab.ne' (hr.1.symm.trans h.1)).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hr).elim]

lemma jointCensoredPDF_outside {μ : ℝ} {σSq : NNReal} {θ α₁ α₂ α₃ α₄ a b : ℝ} {r : ℝ × ℝ}
    (hr : r ∉ (Ioo a b ×ˢ Ioi 0) ∪ (({a} : Set ℝ) ×ˢ Ioi 0) ∪ (({b} : Set ℝ) ×ˢ Ioi 0)) :
    jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r = 0 := by
  simp only [mem_union, not_or] at hr; simp [hr.1.1, hr.1.2, hr.2]

theorem jointCensoredPDF_pos_interior (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0) {θ : ℝ}
    (hθ : 0 < θ) (α₁ α₂ α₃ : ℝ) {α₄ : ℝ} (hα₄ : α₄ ≠ 0) (a b : ℝ) {r : ℝ × ℝ}
    (hr : r ∈ Ioo a b ×ˢ Ioi 0) :
    0 < jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r := by
  rw [jointCensoredPDF_interior hr, jointInteriorPDF_apply]
  exact mul_pos (gaussianPDFReal_pos μ σSq r.1 hσ)
    (gammaPDFReal_pos (sigmoidShape_pos α₁ α₂ α₃ hα₄ r.1) (one_div_pos.mpr hθ) hr.2)

lemma jointCensoredPDF_nonneg (μ : ℝ) (σSq : NNReal) {θ : ℝ} (hθ : 0 < θ)
    (α₁ α₂ α₃ : ℝ) {α₄ : ℝ} (hα₄ : α₄ ≠ 0) (a b : ℝ) (r : ℝ × ℝ) :
    0 ≤ jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r := by
  have hγ (x) := gammaPDFReal_nonneg (sigmoidShape_pos α₁ α₂ α₃ hα₄ x) (one_div_pos.mpr hθ) r.2
  rw [jointCensoredPDF_apply]
  split_ifs <;> first | exact le_rfl | exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hγ _) |
    exact mul_nonneg (gaussianTailLeft_nonneg _ _ _) (hγ _) |
    exact mul_nonneg (gaussianTailRight_nonneg _ _ _) (hγ _)

private lemma measurable_jointInteriorPDF (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ : ℝ) :
    Measurable fun r : ℝ × ℝ ↦ jointInteriorPDF μ σSq θ α₁ α₂ α₃ α₄ r.1 r.2 := by
  have hk : Measurable fun r : ℝ × ℝ ↦ sigmoidShape α₁ α₂ α₃ α₄ r.1 :=
    (measurable_sigmoidShape α₁ α₂ α₃ α₄).comp measurable_fst
  simp only [jointInteriorPDF_def, gammaPDFReal]
  exact ((measurable_gaussianPDFReal μ σSq).comp measurable_fst).mul
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) (by fun_prop)
      measurable_const)

lemma measurable_jointCensoredPDF (μ : ℝ) (σSq : NNReal) (θ α₁ α₂ α₃ α₄ a b : ℝ) :
    Measurable (jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b) := by
  rw [jointCensoredPDF_def]; simp only [jointLeftPDF_def, jointRightPDF_def]
  exact Measurable.ite (measurableSet_Ioo.prod measurableSet_Ioi)
    (measurable_jointInteriorPDF μ σSq θ α₁ α₂ α₃ α₄)
    (Measurable.ite ((measurableSet_singleton a).prod measurableSet_Ioi)
      (((measurable_gammaPDFReal _ _).comp measurable_snd).const_mul _)
      (Measurable.ite ((measurableSet_singleton b).prod measurableSet_Ioi)
        (((measurable_gammaPDFReal _ _).comp measurable_snd).const_mul _) measurable_const))

private lemma lintegral_Ioi_ofReal_mul_gamma {w k θ : ℝ} (hw : 0 ≤ w) (hk : 0 < k)
    (hθ : 0 < θ) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (w * gammaPDFReal k (1 / θ) y)) = ENNReal.ofReal w := by
  have h1 : ∫⁻ y in Ioi (0 : ℝ), gammaPDF k (1 / θ) y = 1 := by
    rw [setLIntegral_congr Ioi_ae_eq_Ici, ← add_zero (∫⁻ y in Ici (0 : ℝ), gammaPDF k (1 / θ) y),
      ← lintegral_gammaPDF_of_nonpos (x := 0) (a := k) (r := 1 / θ) le_rfl,
      ← compl_Ici, lintegral_add_compl _ measurableSet_Ici]
    exact lintegral_gammaPDF_eq_one hk (one_div_pos.mpr hθ)
  simp_rw [ENNReal.ofReal_mul hw]
  rw [lintegral_const_mul _ (measurable_gammaPDFReal k (1 / θ)).ennreal_ofReal]
  exact (congrArg (ENNReal.ofReal w * ·) h1).trans (mul_one _)

private lemma lintegral_map_pair_mul_gamma {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    {c w k θ : ℝ} (hw : 0 ≤ w) (hk : 0 < k) (hθ : 0 < θ)
    (hEq : ∀ y ∈ Ioi (0 : ℝ), f (c, y) = w * gammaPDFReal k (1 / θ) y) :
    (∫⁻ r, ENNReal.ofReal (f r) ∂((volume.restrict (Ioi (0 : ℝ))).map (fun y ↦ (c, y)))) =
      ENNReal.ofReal w :=
  (lintegral_map hf.ennreal_ofReal (measurable_const.prodMk measurable_id')).trans
    ((setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      congrArg ENNReal.ofReal (hEq y hy)).trans (lintegral_Ioi_ofReal_mul_gamma hw hk hθ))

/-- `jointCensoredPDF` is a probability density with respect to `censoredMeasure2D a b`. -/
theorem isProbDensity_jointCensoredPDF (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0) {θ : ℝ}
    (hθ : 0 < θ) (α₁ α₂ α₃ : ℝ) {α₄ : ℝ} (hα₄ : α₄ ≠ 0) {a b : ℝ} (hab : a < b) :
    IsProbDensity (censoredMeasure2D a b) (jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b) := by
  have hmeas := measurable_jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b
  refine isProbDensity_of_lintegral_ofReal_eq_one hmeas
    (jointCensoredPDF_nonneg μ σSq hθ α₁ α₂ α₃ hα₄ a b) ?_
  rw [censoredMeasure2D_def, lintegral_add_measure, lintegral_add_measure]
  have hI0 : (∫⁻ r in Ioo a b ×ˢ Ioi (0 : ℝ),
      ENNReal.ofReal (jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r)) =
      gaussianReal μ σSq (Ioo a b) := by
    rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioi)
      fun _ hr ↦ congrArg ENNReal.ofReal (jointCensoredPDF_interior hr), Measure.volume_eq_prod,
      ← Measure.prod_restrict (Ioo a b) (Ioi (0 : ℝ)), lintegral_prod _
        (measurable_jointInteriorPDF μ σSq θ α₁ α₂ α₃ α₄).ennreal_ofReal.aemeasurable]
    simp_rw [jointInteriorPDF_apply, lintegral_Ioi_ofReal_mul_gamma
      (gaussianPDFReal_nonneg μ σSq _) (sigmoidShape_pos α₁ α₂ α₃ hα₄ _) hθ, ← gaussianPDF_def]
    exact (gaussianReal_apply μ hσ (Ioo a b)).symm
  have hIl : (∫⁻ r, ENNReal.ofReal (jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r)
      ∂((volume.restrict (Ioi (0 : ℝ))).map (fun y ↦ (a, y)))) = gaussianReal μ σSq (Iic a) := by
    rw [lintegral_map_pair_mul_gamma hmeas (gaussianTailLeft_nonneg μ σSq a)
        (sigmoidShape_pos α₁ α₂ α₃ hα₄ a) hθ (fun y hy ↦
          (jointCensoredPDF_left ⟨mem_singleton a, hy⟩).trans (jointLeftPDF_apply ..)),
      gaussianTailLeft_def, ← gaussianReal_apply_eq_integral μ hσ]
  have hIr : (∫⁻ r, ENNReal.ofReal (jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r)
      ∂((volume.restrict (Ioi (0 : ℝ))).map (fun y ↦ (b, y)))) = gaussianReal μ σSq (Ici b) := by
    rw [lintegral_map_pair_mul_gamma hmeas (gaussianTailRight_nonneg μ σSq b)
        (sigmoidShape_pos α₁ α₂ α₃ hα₄ b) hθ (fun y hy ↦
          (jointCensoredPDF_right hab ⟨mem_singleton b, hy⟩).trans (jointRightPDF_apply ..)),
      gaussianTailRight_def, ← gaussianReal_apply_eq_integral μ hσ]
  rw [hI0, hIl, hIr, add_comm (gaussianReal μ σSq (Ioo a b)),
    ← measure_union (disjoint_Iic_Ioo a b) measurableSet_Ioo,
    ← measure_union (disjoint_Iic_union_Ioo_Ici hab) measurableSet_Ici,
    Iic_union_Ioo_union_Ici, measure_univ]

/-- The positive-class probability measure induced by `jointCensoredPDF` is atomless. -/
theorem isAtomless_posMeasure_jointCensored (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0) {θ : ℝ}
    (hθ : 0 < θ) (α₁ α₂ α₃ : ℝ) {α₄ : ℝ} (hα₄ : α₄ ≠ 0) {a b : ℝ} (hab : a < b) :
    IsAtomless (posMeasure (censoredMeasure2D a b)
      (jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b)) := by
  have := isProbabilityMeasure_posMeasure
    (isProbDensity_jointCensoredPDF μ hσ hθ α₁ α₂ α₃ hα₄ hab)
  have := sigmaFinite_censoredMeasure2D a b; have := isAtomless_censoredMeasure2D a b
  rw [posMeasure_def]
  exact IsAtomless.of_absolutelyContinuous (withDensity_absolutelyContinuous _ _)

/-- Appendix B (Eqs. 544–547): optimal binary positive classification domain $D_P^\star$ (with
empty tie assignment $Z_p = \emptyset$) decomposes as $A_+ \cup B_+ \cup C_+$. -/
theorem optBinaryPos_jointCensored_eq
    (μP μN : ℝ) (σSqP σSqN : NNReal) (θP θN α₁P α₂P α₃P α₄P α₁N α₂N α₃N α₄N a b p : ℝ)
    (hab : a < b) :
    optBinaryPos (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
      (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p ∅ =
      {r | r ∈ Ioo a b ×ˢ Ioi 0 ∧
        (1 - p) * jointInteriorPDF μN σSqN θN α₁N α₂N α₃N α₄N r.1 r.2 <
          p * jointInteriorPDF μP σSqP θP α₁P α₂P α₃P α₄P r.1 r.2} ∪
      {r | r ∈ ({a} : Set ℝ) ×ˢ Ioi 0 ∧
        (1 - p) * jointLeftPDF μN σSqN θN α₁N α₂N α₃N α₄N a r.2 <
          p * jointLeftPDF μP σSqP θP α₁P α₂P α₃P α₄P a r.2} ∪
      {r | r ∈ ({b} : Set ℝ) ×ˢ Ioi 0 ∧
        (1 - p) * jointRightPDF μN σSqN θN α₁N α₂N α₃N α₄N b r.2 <
          p * jointRightPDF μP σSqP θP α₁P α₂P α₃P α₄P b r.2} := by
  ext r; simp only [mem_optBinaryPos_iff, mem_empty_iff_false, or_false, mem_union, mem_ofPred_eq]
  by_cases h0 : r ∈ Ioo a b ×ˢ Ioi 0
  · have h1 : r ∉ ({a} : Set ℝ) ×ˢ Ioi 0 := fun h ↦ lt_irrefl a (h.1 ▸ h0.1.1)
    have h2 : r ∉ ({b} : Set ℝ) ×ˢ Ioi 0 := fun h ↦ lt_irrefl b (h.1 ▸ h0.1.2)
    rw [jointCensoredPDF_interior h0, jointCensoredPDF_interior h0]; simp [h0, h1, h2]
  · by_cases h1 : r ∈ ({a} : Set ℝ) ×ˢ Ioi 0
    · have h2 : r ∉ ({b} : Set ℝ) ×ˢ Ioi 0 := fun h ↦ hab.ne (h1.1.symm.trans h.1)
      rw [jointCensoredPDF_left h1, jointCensoredPDF_left h1]; simp [h0, h1, h2]
    · by_cases h2 : r ∈ ({b} : Set ℝ) ×ˢ Ioi 0
      · rw [jointCensoredPDF_right hab h2, jointCensoredPDF_right hab h2]; simp [h0, h1, h2]
      · rw [jointCensoredPDF_outside (by simp [h0, h1, h2]),
          jointCensoredPDF_outside (by simp [h0, h1, h2])]; simp [h0, h1, h2]

/-- Appendix B (Eq. 552): interior $Z^\star(\mathbf{r})$ on $(a, b) \times (0, \infty)$. -/
theorem optLocalAccuracy_jointCensored_interior
    (μP μN : ℝ) (σSqP σSqN : NNReal) (θP θN α₁P α₂P α₃P α₄P α₁N α₂N α₃N α₄N a b p : ℝ)
    {r : ℝ × ℝ} (hr : r ∈ Ioo a b ×ˢ Ioi 0) :
    optLocalAccuracy (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
      (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p r =
      max (p * jointInteriorPDF μP σSqP θP α₁P α₂P α₃P α₄P r.1 r.2)
          ((1 - p) * jointInteriorPDF μN σSqN θN α₁N α₂N α₃N α₄N r.1 r.2) /
        (p * jointInteriorPDF μP σSqP θP α₁P α₂P α₃P α₄P r.1 r.2 +
          (1 - p) * jointInteriorPDF μN σSqN θN α₁N α₂N α₃N α₄N r.1 r.2) := by
  rw [optLocalAccuracy_apply, mixtureDensity_apply,
    jointCensoredPDF_interior hr, jointCensoredPDF_interior hr]

/-- Appendix B (Eq. 553): left-boundary $Z^\star(\mathbf{r})$ on $\{a\} \times (0, \infty)$. -/
theorem optLocalAccuracy_jointCensored_left
    (μP μN : ℝ) (σSqP σSqN : NNReal) (θP θN α₁P α₂P α₃P α₄P α₁N α₂N α₃N α₄N a b p : ℝ)
    {r : ℝ × ℝ} (hr : r ∈ ({a} : Set ℝ) ×ˢ Ioi 0) :
    optLocalAccuracy (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
      (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p r =
      max (p * jointLeftPDF μP σSqP θP α₁P α₂P α₃P α₄P a r.2)
          ((1 - p) * jointLeftPDF μN σSqN θN α₁N α₂N α₃N α₄N a r.2) /
        (p * jointLeftPDF μP σSqP θP α₁P α₂P α₃P α₄P a r.2 +
          (1 - p) * jointLeftPDF μN σSqN θN α₁N α₂N α₃N α₄N a r.2) := by
  rw [optLocalAccuracy_apply, mixtureDensity_apply,
    jointCensoredPDF_left hr, jointCensoredPDF_left hr]

/-- Appendix B (Eq. 554): right-boundary $Z^\star(\mathbf{r})$ on $\{b\} \times (0, \infty)$. -/
theorem optLocalAccuracy_jointCensored_right
    (μP μN : ℝ) (σSqP σSqN : NNReal) (θP θN α₁P α₂P α₃P α₄P α₁N α₂N α₃N α₄N : ℝ)
    {a b : ℝ} (hab : a < b) (p : ℝ) {r : ℝ × ℝ} (hr : r ∈ ({b} : Set ℝ) ×ˢ Ioi 0) :
    optLocalAccuracy (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
      (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p r =
      max (p * jointRightPDF μP σSqP θP α₁P α₂P α₃P α₄P b r.2)
          ((1 - p) * jointRightPDF μN σSqN θN α₁N α₂N α₃N α₄N b r.2) /
        (p * jointRightPDF μP σSqP θP α₁P α₂P α₃P α₄P b r.2 +
          (1 - p) * jointRightPDF μN σSqN θN α₁N α₂N α₃N α₄N b r.2) := by
  rw [optLocalAccuracy_apply, mixtureDensity_apply,
    jointCensoredPDF_right hab hr, jointCensoredPDF_right hab hr]

end CensoredSaliva2D

section TruncatedRenorm

/-- Truncated and renormalized density $\mathbf{1}_s(r) \frac{f(r)}{\int_s f\,d\mu}$ on a
measurable domain $s$ of positive $f$-mass. -/
noncomputable def truncatedRenormDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Set Ω) (f : Ω → ℝ) (r : Ω) : ℝ :=
  s.indicator (fun x ↦ f x / ∫ y in s, f y ∂μ) r

lemma truncatedRenormDensity_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Set Ω) (f : Ω → ℝ) :
    truncatedRenormDensity μ s f = s.indicator (fun x ↦ f x / ∫ y in s, f y ∂μ) := (rfl)

@[simp] lemma truncatedRenormDensity_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Set Ω) (f : Ω → ℝ) (r : Ω) :
    truncatedRenormDensity μ s f r = s.indicator (fun x ↦ f x / ∫ y in s, f y ∂μ) r := (rfl)

lemma measurable_truncatedRenormDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Set Ω) {f : Ω → ℝ} (hs : MeasurableSet s) (hf : Measurable f) :
    Measurable (truncatedRenormDensity μ s f) := by
  rw [truncatedRenormDensity_def]
  exact (hf.div_const _).indicator hs

/-- Truncating and renormalizing a probability density on positive mass gives a density. -/
theorem isProbDensity_truncatedRenorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} {f : Ω → ℝ} (hf : IsProbDensity μ f) (hs : MeasurableSet s)
    (hpos : 0 < ∫ r in s, f r ∂μ) : IsProbDensity μ (truncatedRenormDensity μ s f) := by
  refine isProbDensity_iff.mpr ⟨truncatedRenormDensity_def μ s f ▸
      (hf.aemeasurable.div_const _).indicator hs,
    ?_,
    truncatedRenormDensity_def μ s f ▸ (integrable_indicator_iff hs).mpr
      (hf.integrable.integrableOn.div_const _), ?_⟩
  · filter_upwards [hf.ae_nonneg] with r hr
    rw [truncatedRenormDensity_apply]
    exact indicator_nonneg (fun _ _ ↦ div_nonneg hr hpos.le) r
  · rw [truncatedRenormDensity_def, integral_indicator hs, integral_div, div_self hpos.ne']

/-- The truncated vertical band $\{(x, y) : 0 \le y \le 1\}$ carries strictly positive mass under
the 2D censored Gaussian-Gamma density. -/
theorem setIntegral_truncated_domain_jointCensoredPDF_pos
    (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0) {θ : ℝ} (hθ : 0 < θ)
    (α₁ α₂ α₃ : ℝ) {α₄ : ℝ} (hα₄ : α₄ ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < ∫ r in {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1},
      jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b r ∂censoredMeasure2D a b := by
  have hprob := isProbDensity_jointCensoredPDF μ hσ hθ α₁ α₂ α₃ hα₄ hab
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hprob.ae_nonneg)
    hprob.integrable.integrableOn]
  refine lt_of_lt_of_le (b := volume (Ioo a b ×ˢ Ioc (0 : ℝ) 1)) ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioc]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_pos]; exact sub_pos.mpr hab
  · refine le_trans ?_ (measure_mono (s := Ioo a b ×ˢ Ioc (0 : ℝ) 1) fun (r : ℝ × ℝ) hr ↦
      ⟨(jointCensoredPDF_pos_interior μ hσ hθ α₁ α₂ α₃ hα₄ a b ⟨hr.1, hr.2.1⟩).ne',
        Ioc_subset_Icc_self hr.2⟩)
    rw [← Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioc) |>.trans
      (congrArg _ (inter_eq_left.mpr (prod_mono Subset.rfl Ioc_subset_Ioi_self))),
      censoredMeasure2D_def, add_apply, add_apply]
    exact le_add_of_le_left le_self_add

/-- Section 4 (line 265): truncating `jointCensoredPDF` to $\{(x, y) : 0 \le y \le 1\}$ and
renormalizing defines a probability density with respect to `censoredMeasure2D a b`. -/
theorem isProbDensity_truncated_jointCensoredPDF
    (μ : ℝ) {σSq : NNReal} (hσ : σSq ≠ 0) {θ : ℝ} (hθ : 0 < θ)
    (α₁ α₂ α₃ : ℝ) {α₄ : ℝ} (hα₄ : α₄ ≠ 0) {a b : ℝ} (hab : a < b) :
    IsProbDensity (censoredMeasure2D a b)
      (truncatedRenormDensity (censoredMeasure2D a b) {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1}
        (jointCensoredPDF μ σSq θ α₁ α₂ α₃ α₄ a b)) :=
  isProbDensity_truncatedRenorm (isProbDensity_jointCensoredPDF μ hσ hθ α₁ α₂ α₃ hα₄ hab)
    (measurableSet_Icc.preimage measurable_snd)
    (setIntegral_truncated_domain_jointCensoredPDF_pos μ hσ hθ α₁ α₂ α₃ hα₄ hab)

end TruncatedRenorm

end Papers.arxiv_2202_00494

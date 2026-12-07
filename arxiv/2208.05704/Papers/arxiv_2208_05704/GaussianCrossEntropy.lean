module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Learning Based Joint Coding-Modulation for Digital Semantic Communication Systems",
   arXiv:2208.05704 (v2), https://arxiv.org/abs/2208.05704. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2208_05704.Defs

import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Isotropic Gaussian and Categorical Cross-Entropy Identities

This module formalizes the isotropic multivariate Gaussian density, moment, and cross-entropy
identities (Eq. (15)) and categorical cross-entropy on `Fin M` used in Section III-B
of Bo, Duan, Shao, and Tao (`arXiv:2208.05704v2`):

- Isotropic `m`-dimensional Gaussian laws `isoGaussianMeasure` on `Fin m -> R`, their product
  Lebesgue densities `isoGaussianPDFReal` / `isoGaussianPDF`, Lebesgue Radon-Nikodym derivatives,
  and coordinate moments.
- General verification (`gaussian_unscaled_density_integral_eq`,
  `gaussian_unscaled_density_ne_one`) showing that omitting the exponent `m` on `sigma` in the
  normalizing denominator of Eq. (15) yields total integral `sigma^(m - 1) != 1` for `m >= 2`
  and `sigma != 1`.
- Closed-form Gaussian cross-entropy (`gaussian_refCrossEntropy_eq_mse`) and its channel-output
  expectation (`gaussian_expected_neg_crossEntropy_eq_mse`), formalizing Eq. (15).
- Categorical cross-entropy `categorical_refCrossEntropy_eq_sum` and
  `categorical_refCrossEntropy_eq_toReal_pmfCrossEntropy` on `Fin M` relative to counting measure.

## Main declarations

- `Papers.arxiv_2208_05704.isoGaussianMeasure`: isotropic multivariate Gaussian distribution
  `N(mu, v I_m)` on `Fin m -> R`.
- `Papers.arxiv_2208_05704.isoGaussianPDFReal` / `isoGaussianPDF`: product Gaussian density on
  `Fin m -> R`.
- `Papers.arxiv_2208_05704.gaussian_unscaled_density_integral_eq` /
  `gaussian_unscaled_density_ne_one`: proof showing that the printed normalizing factor
  `((2 * pi)^(m/2) * sigma)⁻¹` integrates to `sigma^(m - 1)` rather than `1`.
- `Papers.arxiv_2208_05704.gaussian_refCrossEntropy_eq_mse`: closed-form cross-entropy between
  two isotropic `m`-dimensional Gaussians in terms of squared Euclidean mean error (Eq. (15)).
- `Papers.arxiv_2208_05704.gaussian_expected_neg_crossEntropy_eq_mse`: expectation over channel
  output `Z_hat` of negative Gaussian cross-entropy (Eq. (15)).
- `Papers.arxiv_2208_05704.categorical_refCrossEntropy_eq_sum`: cross-entropy of categorical
  distributions on `Fin M` relative to `Measure.count`.

## Source correspondence

- `conference_101719.tex` Section III-B (Eq. (15) and the categorical cross-entropy term of
  Corollary 1).
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Topology
open scoped ENNReal NNReal Function

namespace Papers.arxiv_2208_05704

section Helpers

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [h_eq, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Variance parameter `sigma^2 : R>=0` associated with standard deviation `sigma : R`. -/
def stdSqNNReal (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

/-- Definitional unfolding of `stdSqNNReal`. -/
lemma stdSqNNReal_def (σ : ℝ) : stdSqNNReal σ = ⟨σ ^ 2, sq_nonneg σ⟩ := by rw [stdSqNNReal]

@[simp]
lemma coe_stdSqNNReal (σ : ℝ) : (stdSqNNReal σ : ℝ) = σ ^ 2 := by rw [stdSqNNReal_def]; rfl

lemma stdSqNNReal_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : stdSqNNReal σ ≠ 0 := by
  rw [ne_eq, ← NNReal.coe_inj, coe_stdSqNNReal, NNReal.coe_zero]
  exact pow_ne_zero 2 hσ

end Helpers

section IsotropicGaussian

/-- Isotropic `m`-dimensional Gaussian probability measure `N(mu, v I_m)` on `Fin m -> R` with
coordinate mean vector `mu : Fin m -> R` and per-coordinate variance `v : R>=0`. -/
noncomputable def isoGaussianMeasure (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) : Measure (Fin m → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (μ i) v

/-- Definitional unfolding of `isoGaussianMeasure`. -/
lemma isoGaussianMeasure_def (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) :
    isoGaussianMeasure m μ v = Measure.pi fun i ↦ gaussianReal (μ i) v := by
  rw [isoGaussianMeasure]

instance instIsProbabilityMeasure_isoGaussianMeasure (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (isoGaussianMeasure m μ v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i ↦ gaussianReal (μ i) v))

/-- Each coordinate marginal of `isoGaussianMeasure m μ v` is `gaussianReal (μ i) v`. -/
@[simp]
theorem isoGaussianMeasure_map_eval (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) (i : Fin m) :
    (isoGaussianMeasure m μ v).map (Function.eval i) = gaussianReal (μ i) v :=
  (measurePreserving_eval (fun j ↦ gaussianReal (μ j) v) i).map_eq

/-- Real-valued Lebesgue probability density of `N(mu, v I_m)` on `Fin m -> R`, defined as the
product of coordinate Gaussian densities. -/
noncomputable def isoGaussianPDFReal (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) (x : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, gaussianPDFReal (μ i) v (x i)

/-- Definitional unfolding of `isoGaussianPDFReal`. -/
lemma isoGaussianPDFReal_def (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) (x : Fin m → ℝ) :
    isoGaussianPDFReal m μ v x = ∏ i : Fin m, gaussianPDFReal (μ i) v (x i) := by
  rw [isoGaussianPDFReal]

lemma isoGaussianPDFReal_nonneg (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) (x : Fin m → ℝ) :
    0 ≤ isoGaussianPDFReal m μ v x :=
  Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg (μ i) v (x i)

lemma isoGaussianPDFReal_pos (m : ℕ) (μ : Fin m → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : Fin m → ℝ) :
    0 < isoGaussianPDFReal m μ v x :=
  Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos (μ i) v (x i) hv

/-- Closed-form exponential representation of `isoGaussianPDFReal`:
`((2 * pi * v)^(m/2))⁻¹ * exp(-sum_i (x_i - mu_i)^2 / (2 v))`. -/
theorem isoGaussianPDFReal_eq_inv_pow_mul_exp (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0)
    (x : Fin m → ℝ) :
    isoGaussianPDFReal m μ v x =
      (Real.sqrt (2 * Real.pi * (v : ℝ)) ^ m)⁻¹ *
        Real.exp (-(∑ i : Fin m, (x i - μ i) ^ 2) / (2 * (v : ℝ))) := by
  rw [isoGaussianPDFReal_def]
  simp_rw [gaussianPDFReal_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib, inv_pow]

/-- `R>=0∞`-valued Lebesgue density of `N(mu, v I_m)` on `Fin m -> R`. -/
noncomputable def isoGaussianPDF (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) (x : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin m, gaussianPDF (μ i) v (x i)

/-- Definitional unfolding of `isoGaussianPDF`. -/
lemma isoGaussianPDF_def (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) (x : Fin m → ℝ) :
    isoGaussianPDF m μ v x = ∏ i : Fin m, gaussianPDF (μ i) v (x i) := by
  rw [isoGaussianPDF]

lemma isoGaussianPDF_eq_ofReal (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) (x : Fin m → ℝ) :
    isoGaussianPDF m μ v x = ENNReal.ofReal (isoGaussianPDFReal m μ v x) := by
  rw [isoGaussianPDF_def, isoGaussianPDFReal_def]
  simp_rw [gaussianPDF_def]
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg (μ i) v (x i)).symm

@[simp]
lemma toReal_isoGaussianPDF (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) (x : Fin m → ℝ) :
    (isoGaussianPDF m μ v x).toReal = isoGaussianPDFReal m μ v x := by
  rw [isoGaussianPDF_eq_ofReal, ENNReal.toReal_ofReal (isoGaussianPDFReal_nonneg m μ v x)]

@[fun_prop]
lemma measurable_isoGaussianPDF (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) :
    Measurable (isoGaussianPDF m μ v) := by
  rw [funext (isoGaussianPDF_eq_ofReal m μ v)]
  refine ENNReal.measurable_ofReal.comp ?_
  rw [funext (isoGaussianPDFReal_def m μ v)]
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  exact (measurable_gaussianPDFReal (μ i) v).comp (measurable_pi_apply i)

private lemma setLIntegral_pi_prod_volume :
    ∀ (m : ℕ) (f : Fin m → ℝ → ℝ≥0∞) (_ : ∀ i, Measurable (f i))
      (s : Fin m → Set ℝ) (_ : ∀ i, MeasurableSet (s i)),
      ∫⁻ x in Set.univ.pi s, ∏ i : Fin m, f i (x i) ∂(volume : Measure (Fin m → ℝ)) =
        ∏ i : Fin m, ∫⁻ t in s i, f i t ∂volume
  | 0, _, _, s, _ => by
    have hpi : Set.univ.pi s = Set.univ := by
      ext x
      simp
    rw [hpi, setLIntegral_univ]
    simp [← hpi, volume_pi_pi]
  | m + 1, f, hf, s, hs => by
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have himg : e '' (Set.univ.pi s) = s 0 ×ˢ Set.univ.pi (fun j : Fin m ↦ s j.succ) := by
      rw [MeasurableEquiv.image_eq_preimage_symm]
      ext ⟨y0, yrest⟩
      simp [e, Fin.forall_fin_succ]
    have hfn : (fun x : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), f i (x i)) =
        fun x ↦ f 0 (e x).1 * ∏ j : Fin m, f j.succ ((e x).2 j) := by
      ext x
      simp [e, Fin.prod_univ_succ, Fin.tail]
    have hg : Measurable (fun y : Fin m → ℝ ↦ ∏ j : Fin m, f j.succ (y j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    rw [hfn, hmp.setLIntegral_comp_emb e.measurableEmbedding
      (fun p : ℝ × (Fin m → ℝ) ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) (Set.univ.pi s),
      himg, ← Measure.prod_restrict,
      lintegral_prod_mul (f := f 0) (g := fun y : Fin m → ℝ ↦ ∏ j : Fin m, f j.succ (y j))
        (hf 0).aemeasurable hg.aemeasurable,
      setLIntegral_pi_prod_volume m (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
        (fun j ↦ s j.succ) (fun j ↦ hs j.succ),
      Fin.prod_univ_succ]

/-- For nonzero variance `v`, `isoGaussianMeasure m μ v` has Lebesgue density
`isoGaussianPDF m μ v`. -/
theorem isoGaussianMeasure_eq_withDensity (m : ℕ) (μ : Fin m → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    isoGaussianMeasure m μ v = volume.withDensity (isoGaussianPDF m μ v) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [isoGaussianPDF_def]
  rw [setLIntegral_pi_prod_volume m (fun i ↦ gaussianPDF (μ i) v)
    (fun i ↦ measurable_gaussianPDF (μ i) v) s hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (gaussianReal_apply (μ i) hv (s i)).symm

/-- For nonzero variance `v`, `isoGaussianMeasure m μ v` is absolutely continuous with respect to
Lebesgue measure on `Fin m -> R`. -/
theorem isoGaussianMeasure_absolutelyContinuous (m : ℕ) (μ : Fin m → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    isoGaussianMeasure m μ v ≪ volume := by
  rw [isoGaussianMeasure_eq_withDensity m μ hv]
  exact withDensity_absolutelyContinuous _ _

/-- The Lebesgue Radon-Nikodym derivative of `isoGaussianMeasure m μ v` equals `isoGaussianPDF`
almost everywhere with respect to `volume`. -/
theorem rnDeriv_isoGaussianMeasure (m : ℕ) (μ : Fin m → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (isoGaussianMeasure m μ v).rnDeriv volume =ᵐ[volume] isoGaussianPDF m μ v := by
  rw [isoGaussianMeasure_eq_withDensity m μ hv]
  exact Measure.rnDeriv_withDensity _ (measurable_isoGaussianPDF m μ v)

/-- The Lebesgue Radon-Nikodym derivative of `isoGaussianMeasure m μ' v₂` equals
`isoGaussianPDF m μ' v₂` almost everywhere with respect to `isoGaussianMeasure m μ v₁`. -/
theorem rnDeriv_isoGaussianMeasure_ae (m : ℕ) (μ μ' : Fin m → ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (isoGaussianMeasure m μ' v₂).rnDeriv volume =ᵐ[isoGaussianMeasure m μ v₁]
      isoGaussianPDF m μ' v₂ :=
  (isoGaussianMeasure_absolutelyContinuous m μ hv₁).ae_eq (rnDeriv_isoGaussianMeasure m μ' hv₂)

/-- The Lebesgue integral of the properly normalized `m`-dimensional isotropic Gaussian density
`isoGaussianPDFReal m μ v` equals `1` for every nonzero variance `v`. -/
theorem integral_isoGaussianPDFReal_eq_one (m : ℕ) (μ : Fin m → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : Fin m → ℝ, isoGaussianPDFReal m μ v x) = 1 := by
  have huniv : isoGaussianMeasure m μ v Set.univ = 1 := measure_univ
  rw [isoGaussianMeasure_eq_withDensity m μ hv, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  simp_rw [← toReal_isoGaussianPDF m μ v]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (measurable_isoGaussianPDF m μ v).ennreal_toReal.aestronglyMeasurable]
  have hne : ∀ x, isoGaussianPDF m μ v x ≠ ⊤ := fun x ↦ by
    rw [isoGaussianPDF_eq_ofReal]
    exact ENNReal.ofReal_ne_top
  simp_rw [ENNReal.ofReal_toReal (hne _)]
  rw [huniv, ENNReal.toReal_one]

/-- Exact Lebesgue integral of the unscaled density printed in Eq. (15)
(`conference_101719.tex:268`), where the denominator omits the exponent `m` on
`sigma`: for `1 <= m` and `0 < sigma`, the integral over `R^m` equals `sigma^(m - 1)`. -/
theorem gaussian_unscaled_density_integral_eq {m : ℕ} (hm : 1 ≤ m) (μ : Fin m → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : Fin m → ℝ,
        (((2 * Real.pi) ^ ((m : ℝ) / 2) * σ)⁻¹ *
          Real.exp (-(∑ i : Fin m, (x i - μ i) ^ 2) / (2 * σ ^ 2))) =
      σ ^ (m - 1) := by
  have hsqrt : Real.sqrt (2 * Real.pi * σ ^ 2) ^ m = (2 * Real.pi) ^ ((m : ℝ) / 2) * σ ^ m := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hpow : σ ^ m = σ ^ (m - 1) * σ := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_succ]
  have hfn :
      (fun x : Fin m → ℝ ↦
        ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ)⁻¹ *
          Real.exp (-(∑ i : Fin m, (x i - μ i) ^ 2) / (2 * σ ^ 2))) =
      fun x ↦ σ ^ (m - 1) * isoGaussianPDFReal m μ (stdSqNNReal σ) x := by
    ext x
    rw [isoGaussianPDFReal_eq_inv_pow_mul_exp, coe_stdSqNNReal, hsqrt, hpow]
    have h1 : (2 * Real.pi) ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h2 : σ ≠ 0 := hσ.ne'
    have h3 : σ ^ (m - 1) ≠ 0 := pow_ne_zero _ h2
    field_simp [h1, h2, h3]
  rw [hfn, integral_const_mul, integral_isoGaussianPDFReal_eq_one m μ (stdSqNNReal_ne_zero hσ.ne'),
    mul_one]

/-- Disproof of normalization for the unscaled density printed in Eq. (15)
(`conference_101719.tex:268`): for every dimension `m >= 2` and every `sigma > 0`
with `sigma != 1`, the integral of `((2 * pi)^(m/2) * sigma)⁻¹ * exp(-||x - mu||^2 / (2 sigma^2))`
over `R^m` does not equal `1`. -/
theorem gaussian_unscaled_density_ne_one {m : ℕ} (hm : 2 ≤ m) (μ : Fin m → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hσ_ne : σ ≠ 1) :
    (∫ x : Fin m → ℝ,
        (((2 * Real.pi) ^ ((m : ℝ) / 2) * σ)⁻¹ *
          Real.exp (-(∑ i : Fin m, (x i - μ i) ^ 2) / (2 * σ ^ 2)))) ≠ 1 := by
  rw [gaussian_unscaled_density_integral_eq (le_trans (by decide : 1 ≤ 2) hm) μ hσ]
  have hm1 : m - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hm)
  rcases lt_or_gt_of_ne hσ_ne with hlt | hgt
  · exact (pow_lt_one₀ hσ.le hlt hm1).ne
  · exact (one_lt_pow₀ hgt hm1).ne'

/-- First moment of coordinate `i` under `isoGaussianMeasure m μ v` is `μ i`. -/
@[simp]
theorem integral_coord_isoGaussianMeasure (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) (i : Fin m) :
    ∫ x, x i ∂isoGaussianMeasure m μ v = μ i := by
  have hcomp : ∫ t, t ∂((isoGaussianMeasure m μ v).map (Function.eval i)) =
      ∫ x, x i ∂isoGaussianMeasure m μ v :=
    integral_map (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
  rw [← hcomp, isoGaussianMeasure_map_eval, integral_id_gaussianReal]

/-- The squared coordinate deviation `(x i - c)^2` is integrable under `isoGaussianMeasure`. -/
theorem integrable_coord_sub_sq_isoGaussianMeasure (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0)
    (c : ℝ) (i : Fin m) :
    Integrable (fun x : Fin m → ℝ ↦ (x i - c) ^ 2) (isoGaussianMeasure m μ v) := by
  have hmp : MeasurePreserving (Function.eval i) (isoGaussianMeasure m μ v)
      (gaussianReal (μ i) v) :=
    measurePreserving_eval (fun j ↦ gaussianReal (μ j) v) i
  have hmem : MemLp (fun t : ℝ ↦ t - c) 2 (gaussianReal (μ i) v) :=
    (memLp_id_gaussianReal 2).sub (memLp_const c)
  have hcomp : MemLp (fun x : Fin m → ℝ ↦ x i - c) 2 (isoGaussianMeasure m μ v) :=
    hmem.comp_measurePreserving hmp
  simpa [memLp_two_iff_integrable_sq hcomp.aestronglyMeasurable] using hcomp

/-- Second central moment of coordinate `i` under `isoGaussianMeasure m μ v` equals `v`. -/
theorem integral_coord_sub_sq_isoGaussianMeasure (m : ℕ) (μ : Fin m → ℝ) (v : ℝ≥0) (i : Fin m) :
    ∫ x, (x i - μ i) ^ 2 ∂isoGaussianMeasure m μ v = (v : ℝ) := by
  have hcomp : ∫ t, (t - μ i) ^ 2 ∂((isoGaussianMeasure m μ v).map (Function.eval i)) =
      ∫ x, (x i - μ i) ^ 2 ∂isoGaussianMeasure m μ v :=
    integral_map (measurable_pi_apply i).aemeasurable
      (by fun_prop : Continuous fun t : ℝ ↦ (t - μ i) ^ 2).aestronglyMeasurable
  rw [← hcomp, isoGaussianMeasure_map_eval]
  have hvar := variance_fun_id_gaussianReal (μ := μ i) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  exact hvar

/-- Second non-central moment `E[(X_i - mu_hat_i)^2] = v + (mu_i - mu_hat_i)^2` under
`isoGaussianMeasure m μ v`. -/
theorem integral_coord_sub_shifted_sq_isoGaussianMeasure (m : ℕ) (μ μ_hat : Fin m → ℝ)
    (v : ℝ≥0) (i : Fin m) :
    ∫ x, (x i - μ_hat i) ^ 2 ∂isoGaussianMeasure m μ v = (v : ℝ) + (μ i - μ_hat i) ^ 2 := by
  have h_id : (fun x : Fin m → ℝ ↦ (x i - μ_hat i) ^ 2) =
      fun x ↦ (x i - μ i) ^ 2 + (2 * (μ i - μ_hat i) * x i -
        (2 * (μ i - μ_hat i) * μ i - (μ i - μ_hat i) ^ 2)) := by
    ext x
    ring
  have h1 := integrable_coord_sub_sq_isoGaussianMeasure m μ v (μ i) i
  have hmem_coord : Integrable (fun x : Fin m → ℝ ↦ x i) (isoGaussianMeasure m μ v) := by
    have h_id_int : Integrable id (gaussianReal (μ i) v) :=
      (memLp_id_gaussianReal (μ := μ i) (v := v) 1).integrable le_rfl
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp
      (by rw [isoGaussianMeasure_map_eval]; exact h_id_int)
  have h2 : Integrable (fun x : Fin m → ℝ ↦ 2 * (μ i - μ_hat i) * x i -
      (2 * (μ i - μ_hat i) * μ i - (μ i - μ_hat i) ^ 2)) (isoGaussianMeasure m μ v) :=
    (hmem_coord.const_mul _).sub (integrable_const _)
  rw [h_id, integral_add h1 h2, integral_sub (hmem_coord.const_mul _) (integrable_const _),
    integral_const_mul, integral_coord_sub_sq_isoGaussianMeasure,
    integral_coord_isoGaussianMeasure, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The squared Euclidean distance `sum_i (x_i - mu_hat_i)^2` is integrable under
`isoGaussianMeasure m μ v`. -/
theorem integrable_sum_sq_isoGaussianMeasure (m : ℕ) (μ μ_hat : Fin m → ℝ) (v : ℝ≥0) :
    Integrable (fun x : Fin m → ℝ ↦ ∑ i : Fin m, (x i - μ_hat i) ^ 2)
      (isoGaussianMeasure m μ v) :=
  integrable_finset_sum_aux _ _ fun i _ ↦
    integrable_coord_sub_sq_isoGaussianMeasure m μ v (μ_hat i) i

/-- Expected squared Euclidean distance `E[||X - mu_hat||_2^2] = m * v + ||mu - mu_hat||_2^2`
under `isoGaussianMeasure m μ v`. -/
theorem integral_sum_sq_isoGaussianMeasure (m : ℕ) (μ μ_hat : Fin m → ℝ) (v : ℝ≥0) :
    ∫ x, ∑ i : Fin m, (x i - μ_hat i) ^ 2 ∂isoGaussianMeasure m μ v =
      (m : ℝ) * (v : ℝ) + ∑ i : Fin m, (μ i - μ_hat i) ^ 2 := by
  rw [integral_finset_sum_aux _ _ fun i _ ↦
    integrable_coord_sub_sq_isoGaussianMeasure m μ v (μ_hat i) i]
  simp_rw [integral_coord_sub_shifted_sq_isoGaussianMeasure]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end IsotropicGaussian

section GaussianCrossEntropy

private lemma log_gaussianPDFReal_eq {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (m_i x_i : ℝ) :
    Real.log (gaussianPDFReal m_i (stdSqNNReal σ₂) x_i) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - Real.log σ₂ -
        (x_i - m_i) ^ 2 / (2 * σ₂ ^ 2) := by
  rw [gaussianPDFReal_def, coe_stdSqNNReal]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * σ₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp, Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (pow_ne_zero 2 hσ₂.ne'),
    Real.log_pow]
  push_cast
  ring

/-- Closed-form log-density of `N(mu_hat, sigma_2^2 I_m)` on `Fin m -> R` for `sigma_2 > 0`. -/
theorem log_isoGaussianPDFReal_eq {m : ℕ} (μ_hat : Fin m → ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂)
    (x : Fin m → ℝ) :
    Real.log (isoGaussianPDFReal m μ_hat (stdSqNNReal σ₂) x) =
      -(m : ℝ) / 2 * Real.log (2 * Real.pi) - (m : ℝ) * Real.log σ₂ -
        (1 / (2 * σ₂ ^ 2)) * ∑ i : Fin m, (x i - μ_hat i) ^ 2 := by
  have hv₂ : stdSqNNReal σ₂ ≠ 0 := stdSqNNReal_ne_zero hσ₂.ne'
  rw [isoGaussianPDFReal_def, Real.log_prod fun i _ ↦
    (gaussianPDFReal_pos (μ_hat i) _ (x i) hv₂).ne']
  simp_rw [log_gaussianPDFReal_eq hσ₂]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_div]
  ring

/-- **Equation (15) (pointwise Gaussian cross-entropy)**:
For `p = N(mu, sigma_1^2 I_m)` and `q = N(mu_hat, sigma_2^2 I_m)` with `sigma_1, sigma_2 > 0`,
`CE_vol(p || q) = a * sum_i (mu_i - mu_hat_i)^2 - b`, where `a = 1 / (2 * sigma_2^2)` and
`b = -(m / 2) log(2 * pi) - m * log(sigma_2) - m * sigma_1^2 / (2 * sigma_2^2)`. -/
theorem gaussian_refCrossEntropy_eq_mse {m : ℕ} (μ μ_hat : Fin m → ℝ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    refCrossEntropy volume
        (isoGaussianMeasure m μ (stdSqNNReal σ₁))
        (isoGaussianMeasure m μ_hat (stdSqNNReal σ₂)) =
      (1 / (2 * σ₂ ^ 2)) * (∑ i : Fin m, (μ i - μ_hat i) ^ 2) -
        (-(m : ℝ) / 2 * Real.log (2 * Real.pi) - (m : ℝ) * Real.log σ₂ -
          (m : ℝ) * σ₁ ^ 2 / (2 * σ₂ ^ 2)) := by
  have hv₁ : stdSqNNReal σ₁ ≠ 0 := stdSqNNReal_ne_zero hσ₁.ne'
  have hv₂ : stdSqNNReal σ₂ ≠ 0 := stdSqNNReal_ne_zero hσ₂.ne'
  have hae : (fun x : Fin m → ℝ ↦
      Real.log (((isoGaussianMeasure m μ_hat (stdSqNNReal σ₂)).rnDeriv volume x).toReal)) =ᵐ[
        isoGaussianMeasure m μ (stdSqNNReal σ₁)]
      fun x ↦ -(m : ℝ) / 2 * Real.log (2 * Real.pi) - (m : ℝ) * Real.log σ₂ -
        (1 / (2 * σ₂ ^ 2)) * ∑ i : Fin m, (x i - μ_hat i) ^ 2 := by
    filter_upwards [rnDeriv_isoGaussianMeasure_ae m μ μ_hat hv₁ hv₂] with x hx
    rw [hx, toReal_isoGaussianPDF, log_isoGaussianPDFReal_eq μ_hat hσ₂ x]
  have hint_sq : Integrable (fun x : Fin m → ℝ ↦ ∑ i : Fin m, (x i - μ_hat i) ^ 2)
      (isoGaussianMeasure m μ (stdSqNNReal σ₁)) :=
    integrable_sum_sq_isoGaussianMeasure m μ μ_hat (stdSqNNReal σ₁)
  rw [refCrossEntropy_def, integral_congr_ae hae,
    integral_sub (integrable_const _) (hint_sq.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_sum_sq_isoGaussianMeasure, coe_stdSqNNReal]
  ring

/-- **Equation (15) (channel-output expectation)**:
Taking expectation over `zhat ~ P_Zhat` when `p(x | zhat) = N(mu(zhat), sigma_1^2 I_m)` and
`p_{de,o}(x_hat | zhat, psi) = N(f_psi(zhat), sigma_2^2 I_m)` yields
`-E[CE_vol(p(x | zhat) || p_{de,o}(x_hat | zhat, psi))]`
`= -a * E[||mu(zhat) - f_psi(zhat)||_2^2] + b`.
-/
theorem gaussian_expected_neg_crossEntropy_eq_mse {𝒵hat : Type*} [MeasurableSpace 𝒵hat]
    (P_Zhat : Measure 𝒵hat) [IsProbabilityMeasure P_Zhat]
    {m : ℕ} (μ f_psi : 𝒵hat → Fin m → ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hint : Integrable (fun zhat ↦ ∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) P_Zhat) :
    -∫ zhat, refCrossEntropy volume
        (isoGaussianMeasure m (μ zhat) (stdSqNNReal σ₁))
        (isoGaussianMeasure m (f_psi zhat) (stdSqNNReal σ₂)) ∂P_Zhat =
      -(1 / (2 * σ₂ ^ 2)) *
          ∫ zhat, (∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) ∂P_Zhat +
        (-(m : ℝ) / 2 * Real.log (2 * Real.pi) - (m : ℝ) * Real.log σ₂ -
          (m : ℝ) * σ₁ ^ 2 / (2 * σ₂ ^ 2)) := by
  simp_rw [gaussian_refCrossEntropy_eq_mse _ _ hσ₁ hσ₂]
  rw [integral_sub (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

end GaussianCrossEntropy

section CategoricalCrossEntropy

private lemma pmf_toMeasure_eq_withDensity_count {M : ℕ} (q : PMF (Fin M)) :
    q.toMeasure = (Measure.count : Measure (Fin M)).withDensity q := by
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [q.toMeasure_apply_singleton s (measurableSet_singleton s),
    withDensity_apply _ (measurableSet_singleton s),
    lintegral_singleton]
  simp

/-- Categorical semantic cross-entropy on `S = Fin M` with respect to counting measure:
for `p, q : PMF (Fin M)`, `CE_count(p || q) = sum_{m : Fin M} -p(m) log q(m)`. -/
theorem categorical_refCrossEntropy_eq_sum {M : ℕ} (p q : PMF (Fin M)) :
    refCrossEntropy Measure.count p.toMeasure q.toMeasure =
      ∑ m : Fin M, -(p m).toReal * Real.log (q m).toReal := by
  have hrn : q.toMeasure.rnDeriv Measure.count =ᵐ[p.toMeasure] q := by
    have hac : p.toMeasure ≪ (Measure.count : Measure (Fin M)) := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
      have hemp : s = ∅ := Measure.count_eq_zero_iff.mp hs0
      simp [hemp]
    refine hac.ae_eq ?_
    rw [pmf_toMeasure_eq_withDensity_count q]
    exact Measure.rnDeriv_withDensity Measure.count (measurable_of_countable q)
  have hae :
      (fun s : Fin M ↦ Real.log ((q.toMeasure.rnDeriv Measure.count s).toReal)) =ᵐ[p.toMeasure]
        fun s ↦ Real.log (q s).toReal := by
    filter_upwards [hrn] with s hs
    rw [hs]
  rw [refCrossEntropy_def, integral_congr_ae hae,
    integral_fintype Integrable.of_finite, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Measure.real, p.toMeasure_apply_singleton s (measurableSet_singleton s),
    smul_eq_mul]
  ring

/-- Equality between counting-measure `refCrossEntropy` and `(pmfCrossEntropy p q).toReal` on
`Fin M`. -/
theorem categorical_refCrossEntropy_eq_toReal_pmfCrossEntropy {M : ℕ} (p q : PMF (Fin M))
    (hsub : p.support ⊆ q.support) :
    refCrossEntropy Measure.count p.toMeasure q.toMeasure = (pmfCrossEntropy p q).toReal := by
  rw [categorical_refCrossEntropy_eq_sum p q, pmfCrossEntropy_fintype hsub]
  have hnn : 0 ≤ ∑ m : Fin M, -(p m).toReal * Real.log (q m).toReal := by
    refine Finset.sum_nonneg fun m _ ↦ ?_
    by_cases hpm : p m = 0
    · simp [hpm]
    · have hqm : q m ≠ 0 := hsub ((p.mem_support_iff m).2 hpm)
      nlinarith [ENNReal.toReal_nonneg (a := p m),
        Real.log_nonpos (ENNReal.toReal_pos hqm (q.apply_ne_top m)).le
          (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one m))]
  rw [ENNReal.toReal_ofReal hnn]

end CategoricalCrossEntropy

end Papers.arxiv_2208_05704

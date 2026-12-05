module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13241.Diffraction

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Continuous 3D Gaussian Density Smearing, Deconvolution, and PME Truncation

Formalization (under standard Lean axioms) of continuous 3D Gaussian atomic-density smearing,
exact reciprocal-space deconvolution for single- and multi-species electron structure amplitudes,
intermediate-scattering cross-amplitudes, static structure factors, and scattering intensities,
and Particle-Mesh-Ewald (PME) cubic real- and reciprocal-space exponential truncation bounds in
`namespace Papers.arxiv_2204_13241` from Shaswat Mohanty, Christopher B. Cooper, Hui Wang,
Mengning Liang, and Wei Cai, *Computational Approaches to Model X-ray Photon Correlation
Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`, Sections 3 and 3.2).

## Main declarations

- **Gaussian smearing & deconvolution**: `gaussianSmearingKernel`, `gaussianSmearingKernel_def`,
  `gaussianSmearingKernel_zero_eta`, `gaussianSmearingKernel_pos`, `gaussianSmearingKernel_nonneg`,
  `smearedAtomicDensity`, `smearedAtomicDensity_def`,
  `smearedAtomicDensity_eq_totalElectronDensity`,
  `gaussianSmearingFormFactor`, `gaussianSmearingFormFactor_def`, `gaussianSmearingFormFactor_zero`,
  `gaussianSmearingFormFactor_pos`, `integrable_gaussianSmearingKernel`,
  `integral_gaussianSmearingKernel`, `spatialFourierTransform_gaussianSmearingKernel`,
  `integrable_smearedAtomicDensity`, `spatialFourierTransform_smearedAtomicDensity`,
  `integral_smearedAtomicDensity`, `electronStructureAmplitude_eq_smearedAtomicDensity`,
  `speciesSmearedDensity`, `speciesSmearedDensity_def`, `sum_speciesSmearedDensity`,
  `integrable_speciesSmearedDensity`, `spatialFourierTransform_speciesSmearedDensity`,
  `electronStructureAmplitude_eq_sum_species_smeared`,
  `crossAmplitude_atomic_eq_smearedAtomicDensity`,
  `crossAmplitude_electron_eq_smearedAtomicDensity`,
  `ofReal_pureStructureFactor_eq_smearedAtomicDensity`,
  `pureStructureFactor_eq_smearedAtomicDensity`,
  `ofReal_scatteringIntensity_eq_smearedAtomicDensity`,
  `scatteringIntensity_eq_smearedAtomicDensity`.
- **PME cubic truncation**: `truncatedGaussianSmearingKernel`,
  `truncatedGaussianSmearingKernel_def`, `truncatedGaussianSmearingKernel_of_le`,
  `truncatedGaussianSmearingKernel_of_not_le`, `integrable_truncatedGaussianSmearingKernel`,
  `truncatedSmearedAtomicDensity`, `truncatedSmearedAtomicDensity_def`,
  `integrable_truncatedSmearedAtomicDensity`, `gaussianSmearingKernel_le_of_not_forall_abs_le`,
  `integral_abs_gaussianSmearingKernel_sub_le`, `integral_abs_smearedAtomicDensity_sub_le`,
  `norm_spatialFourierTransform_smearedAtomicDensity_sub_le`.

## Source correspondence

- `XPCS_paper.tex`:
  - Section 3, line 459 (multi-species generalization of the smearing method via
    `speciesSmearedDensity` and `electronStructureAmplitude_eq_sum_species_smeared`).
  - Section 3.2, lines 515--580 (,  on line 522,
    PME cubic truncation on lines 531--538,  on line 543,
     on line 550,  on lines 557--561,
    $\tilde{S}(\bm{q}, t)$ on lines 567--569, and  on lines 575--578).

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2204_13241

/-! ### 1. Continuous 3D Gaussian Smearing and Exact Fourier Deconvolution -/

/-- Three-dimensional isotropic Gaussian smearing kernel
$G_\eta(\bm{x}) = (1/(\sqrt{2\pi}\,\eta))^3 \exp(-|\bm{x}|^2 / (2\eta^2))$. -/
noncomputable def gaussianSmearingKernel (η : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3 * Real.exp (-‖x‖ ^ 2 / (2 * η ^ 2))

theorem gaussianSmearingKernel_def (η : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gaussianSmearingKernel η x =
      (1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3 * Real.exp (-‖x‖ ^ 2 / (2 * η ^ 2)) := by
  unfold gaussianSmearingKernel; rfl

@[simp, grind =]
theorem gaussianSmearingKernel_zero_eta (x : EuclideanSpace ℝ (Fin 3)) :
    gaussianSmearingKernel 0 x = 0 := by simp [gaussianSmearingKernel_def]

/-- For positive width `0 < η`, the 3D Gaussian smearing kernel is everywhere strictly positive. -/
theorem gaussianSmearingKernel_pos {η : ℝ} (hη : 0 < η) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < gaussianSmearingKernel η x := by rw [gaussianSmearingKernel_def]; positivity

/-- For nonnegative width `0 ≤ η`, the 3D Gaussian smearing kernel is everywhere nonnegative. -/
theorem gaussianSmearingKernel_nonneg {η : ℝ} (hη : 0 ≤ η) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ gaussianSmearingKernel η x := by rw [gaussianSmearingKernel_def]; positivity

/-- Smeared atomic number density field
$\rho^\eta(\bm{r}) = \sum_{i=1}^N G_\eta(\bm{r}-\bm{r}_i)$. -/
noncomputable def smearedAtomicDensity {N : ℕ} (η : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin N, gaussianSmearingKernel η (x - r i)

theorem smearedAtomicDensity_def {N : ℕ} (η : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    smearedAtomicDensity η r x = ∑ i : Fin N, gaussianSmearingKernel η (x - r i) := by
  unfold smearedAtomicDensity; rfl

/-- Identification of `smearedAtomicDensity η r` with `totalElectronDensity`. -/
theorem smearedAtomicDensity_eq_totalElectronDensity {N : ℕ} (η : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    smearedAtomicDensity η r = totalElectronDensity (fun _ ↦ gaussianSmearingKernel η) r := by
  ext x; rw [smearedAtomicDensity_def, totalElectronDensity_def]

/-- Reciprocal-space Gaussian smearing form factor $f^\eta(\bm{q}) = \exp(-|\bm{q}|^2\eta^2/2)$. -/
noncomputable def gaussianSmearingFormFactor (η : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-‖q‖ ^ 2 * η ^ 2 / 2)

theorem gaussianSmearingFormFactor_def (η : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    gaussianSmearingFormFactor η q = Real.exp (-‖q‖ ^ 2 * η ^ 2 / 2) := by
  unfold gaussianSmearingFormFactor; rfl

@[simp, grind =]
theorem gaussianSmearingFormFactor_zero (η : ℝ) :
    gaussianSmearingFormFactor η 0 = 1 := by simp [gaussianSmearingFormFactor_def]

/-- The reciprocal-space Gaussian smearing form factor is everywhere strictly positive. -/
theorem gaussianSmearingFormFactor_pos (η : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    0 < gaussianSmearingFormFactor η q := by
  rw [gaussianSmearingFormFactor_def]; exact Real.exp_pos _

private lemma gaussian_scale_rpow_three_halves {η : ℝ} (hη : 0 < η) :
    (Real.pi / (2 * η ^ 2)⁻¹) ^ ((3 : ℝ) / 2) = (Real.sqrt (2 * Real.pi) * η) ^ 3 := by
  have hs_pos : 0 < Real.sqrt (2 * Real.pi) * η := by positivity
  have hbase : Real.pi / (2 * η ^ 2)⁻¹ = (Real.sqrt (2 * Real.pi) * η) ^ 2 := by
    rw [div_inv_eq_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hbase, ← Real.rpow_natCast (Real.sqrt (2 * Real.pi) * η) 2, ← Real.rpow_mul hs_pos.le]
  norm_num

/-- For `η > 0`, `gaussianSmearingKernel η` is Bochner-integrable over $\mathbb{R}^3$. -/
theorem integrable_gaussianSmearingKernel {η : ℝ} (hη : 0 < η) :
    Integrable (gaussianSmearingKernel η) := by
  let b : ℝ := (2 * η ^ 2)⁻¹
  have hb : 0 < (b : ℂ).re := by simp only [b, Complex.ofReal_re]; positivity
  have hcexp := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin 3) (b := (b : ℂ)) hb 0 0
  have hre : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
    refine hcexp.re.congr (ae_of_all _ fun x ↦ ?_)
    have harg : -(b : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ↑(inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) x) =
        ((-b * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    change (Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 +
      0 * ↑(inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) x))).re = Real.exp (-b * ‖x‖ ^ 2)
    rw [harg, Complex.exp_ofReal_re]
  refine (hre.const_mul ((1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3)).congr (ae_of_all _ fun x ↦ ?_)
  rw [gaussianSmearingKernel_def]; dsimp only [b]; ring_nf

/-- Unit-mass normalization of `gaussianSmearingKernel η` over $\mathbb{R}^3$ for `η > 0`. -/
theorem integral_gaussianSmearingKernel {η : ℝ} (hη : 0 < η) :
    ∫ x : EuclideanSpace ℝ (Fin 3), gaussianSmearingKernel η x = 1 := by
  let b : ℝ := (2 * η ^ 2)⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  have hs_ne : Real.sqrt (2 * Real.pi) * η ≠ 0 := by positivity
  have hrew : gaussianSmearingKernel η = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3 * Real.exp (-b * ‖x‖ ^ 2) := by
    ext x; rw [gaussianSmearingKernel_def]; congr 2; dsimp only [b]; ring
  rw [hrew, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 3)) hb,
    finrank_euclideanSpace_fin, Nat.cast_ofNat, gaussian_scale_rpow_three_halves hη]
  field_simp [hs_ne]

/-- Exact 3D spatial Fourier transform of `gaussianSmearingKernel η` (`η > 0`):
$\hat{G}_\eta(\bm{q}) = f^\eta(\bm{q}) = \exp(-|\bm{q}|^2\eta^2/2)$. -/
theorem spatialFourierTransform_gaussianSmearingKernel {η : ℝ} (hη : 0 < η)
    (q : EuclideanSpace ℝ (Fin 3)) :
    spatialFourierTransform (gaussianSmearingKernel η) q =
      (gaussianSmearingFormFactor η q : ℂ) := by
  let b : ℝ := (2 * η ^ 2)⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  have hbc : 0 < (b : ℂ).re := by simp [hb]
  have hrew : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (gaussianSmearingKernel η x : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x))) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        (((1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3 : ℝ) : ℂ) *
          Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 + (-Complex.I) * ↑(inner ℝ q x)) := by
    ext x; rw [gaussianSmearingKernel_def, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp,
      ← Complex.exp_add]; congr 2; dsimp only [b]; push_cast; ring
  rw [spatialFourierTransform_def, hrew, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (ι := Fin 3) (b := (b : ℂ)) hbc (-Complex.I) q, Fintype.card_fin]
  have hpref : (((1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3 : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (b : ℂ)) ^ ((↑(3 : ℕ) : ℂ) / 2) = 1 := by
    have hdiv : ((Real.pi : ℂ) / (b : ℂ)) ^ ((↑(3 : ℕ) : ℂ) / 2) =
        (((Real.pi / b) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le)]; norm_num
    rw [hdiv, gaussian_scale_rpow_three_halves hη, ← Complex.ofReal_mul]
    have hs_ne_real : Real.sqrt (2 * Real.pi) * η ≠ 0 := by positivity
    rw [show (1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3 * (Real.sqrt (2 * Real.pi) * η) ^ 3 = 1 by
      field_simp [hs_ne_real], Complex.ofReal_one]
  have hexp : Complex.exp ((-Complex.I) ^ 2 * (‖q‖ : ℂ) ^ 2 / (4 * (b : ℂ))) =
      (gaussianSmearingFormFactor η q : ℂ) := by
    have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
    rw [gaussianSmearingFormFactor_def, Complex.ofReal_exp]
    congr 1; dsimp only [b]; push_cast; rw [neg_sq, Complex.I_sq]; field_simp [hη_ne]; ring
  rw [← mul_assoc, hpref, one_mul, hexp]

/-- For `η > 0`, `smearedAtomicDensity η r` is Bochner-integrable over $\mathbb{R}^3$. -/
theorem integrable_smearedAtomicDensity {N : ℕ} {η : ℝ} (hη : 0 < η)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Integrable (smearedAtomicDensity η r) := by
  rw [smearedAtomicDensity_eq_totalElectronDensity]
  exact integrable_totalElectronDensity r fun _ ↦ integrable_gaussianSmearingKernel hη

/-- Spatial Fourier transform of the smeared atomic density (`η > 0`):
$p^\eta(\bm{q}) = f^\eta(\bm{q})\,p(\bm{q})$. -/
theorem spatialFourierTransform_smearedAtomicDensity {N : ℕ} {η : ℝ} (hη : 0 < η)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    spatialFourierTransform (smearedAtomicDensity η r) q =
      (gaussianSmearingFormFactor η q : ℂ) * atomicStructureAmplitude r q := by
  rw [smearedAtomicDensity_eq_totalElectronDensity,
    spatialFourierTransform_totalElectronDensity r (fun _ ↦ integrable_gaussianSmearingKernel hη)
      (fun _ ↦ spatialFourierTransform_gaussianSmearingKernel hη q),
    electronStructureAmplitude_const r (fun _ ↦ rfl)]

/-- Total spatial integral of `smearedAtomicDensity η r` over $\mathbb{R}^3$ equals `N`
(`η > 0`). -/
theorem integral_smearedAtomicDensity {N : ℕ} {η : ℝ} (hη : 0 < η)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3), smearedAtomicDensity η r x = (N : ℝ) := by
  have h0 := spatialFourierTransform_smearedAtomicDensity hη r 0
  rw [spatialFourierTransform_zero, gaussianSmearingFormFactor_zero, Complex.ofReal_one, one_mul,
    atomicStructureAmplitude_zero] at h0
  exact Complex.ofReal_injective h0

/-- Exact Fourier deconvolution of `electronStructureAmplitude` (`η > 0`):
$p^{\mathrm{e}}(\bm{q}) = (f_0 / f^\eta(\bm{q}))\,p^\eta(\bm{q})$. -/
theorem electronStructureAmplitude_eq_smearedAtomicDensity {N : ℕ} {η f₀ : ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hη : 0 < η) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hf : ∀ i : Fin N, f i q = f₀) :
    electronStructureAmplitude f r q =
      ((f₀ / gaussianSmearingFormFactor η q : ℝ) : ℂ) *
        spatialFourierTransform (smearedAtomicDensity η r) q := by
  have hfη : (gaussianSmearingFormFactor η q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gaussianSmearingFormFactor_pos η q).ne'
  rw [electronStructureAmplitude_const r hf, spatialFourierTransform_smearedAtomicDensity hη,
    Complex.ofReal_div]
  field_simp [hfη]

/-- Species-partial Gaussian-smeared atomic number density field
$\rho_s^\eta(\bm{r}) = \sum_{i : \mathrm{species}(i) = s} G_\eta(\bm{r} - \bm{r}_i)$
for a multi-species sample with species assignment `species : Fin N → S`. -/
noncomputable def speciesSmearedDensity {N : ℕ} {S : Type*} [DecidableEq S] (η : ℝ)
    (species : Fin N → S) (s : S) (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin N, if species i = s then gaussianSmearingKernel η (x - r i) else 0

theorem speciesSmearedDensity_def {N : ℕ} {S : Type*} [DecidableEq S] (η : ℝ)
    (species : Fin N → S) (s : S) (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    speciesSmearedDensity η species s r x =
      ∑ i : Fin N, if species i = s then gaussianSmearingKernel η (x - r i) else 0 := by
  unfold speciesSmearedDensity; rfl

/-- Partition of the total smeared atomic density across particle species. -/
theorem sum_speciesSmearedDensity {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (η : ℝ)
    (species : Fin N → S) (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ s : S, speciesSmearedDensity η species s r x = smearedAtomicDensity η r x := by
  simp only [speciesSmearedDensity_def, smearedAtomicDensity_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_eq_single (species i) (fun s _ hs ↦ ite_eq_right fun h0 ↦ hs h0.symm)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp

/-- For `η > 0`, `speciesSmearedDensity η species s r` is Bochner-integrable over $\mathbb{R}^3$. -/
theorem integrable_speciesSmearedDensity {N : ℕ} {S : Type*} [DecidableEq S] {η : ℝ}
    (hη : 0 < η) (species : Fin N → S) (s : S) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Integrable (speciesSmearedDensity η species s r) := by
  have heq : speciesSmearedDensity η species s r =
      totalElectronDensity
        (fun i x ↦ if species i = s then gaussianSmearingKernel η x else 0) r := by
    ext x; rw [speciesSmearedDensity_def, totalElectronDensity_def]
  rw [heq]
  refine integrable_totalElectronDensity r fun i ↦ ?_
  by_cases hi : species i = s <;> simp [hi, integrable_gaussianSmearingKernel hη]

/-- Spatial Fourier transform of the species-partial smeared atomic density (`η > 0`):
$\hat{\rho}_s^\eta(\bm{q}) = f^\eta(\bm{q}) \sum_{i : \mathrm{species}(i) = s}
\mathrm{e}^{-\mathrm{i}\bm{q}\cdot\bm{r}_i}$. -/
theorem spatialFourierTransform_speciesSmearedDensity {N : ℕ} {S : Type*} [DecidableEq S]
    {η : ℝ} (hη : 0 < η) (species : Fin N → S) (s : S)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    spatialFourierTransform (speciesSmearedDensity η species s r) q =
      (gaussianSmearingFormFactor η q : ℂ) *
        ∑ i : Fin N,
          if species i = s then Complex.exp (-Complex.I * ↑(inner ℝ q (r i))) else 0 := by
  have heq : speciesSmearedDensity η species s r =
      totalElectronDensity
        (fun i x ↦ if species i = s then gaussianSmearingKernel η x else 0) r := by
    ext x; rw [speciesSmearedDensity_def, totalElectronDensity_def]
  rw [heq]
  have hft := spatialFourierTransform_totalElectronDensity
    (ρe := fun i x ↦ if species i = s then gaussianSmearingKernel η x else 0)
    (f := fun i q' ↦ if species i = s then gaussianSmearingFormFactor η q' else 0)
    r (q := q)
    (fun i ↦ by
      by_cases hi : species i = s
      · simpa [hi] using integrable_gaussianSmearingKernel hη
      · simp [hi])
    (fun i ↦ by
      by_cases hi : species i = s
      · simpa [hi] using spatialFourierTransform_gaussianSmearingKernel hη q
      · simp [hi, spatialFourierTransform_def])
  rw [hft, electronStructureAmplitude_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : species i = s <;> simp [hi]

/-- Multi-species Fourier deconvolution of `electronStructureAmplitude` (`η > 0`):
$p^{\mathrm{e}}(\bm{q}) = \sum_s (f_s(\bm{q}) / f^\eta(\bm{q}))\,\hat{\rho}_s^\eta(\bm{q})$. -/
theorem electronStructureAmplitude_eq_sum_species_smeared {N : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (species : Fin N → S)
    (fSpec : S → EuclideanSpace ℝ (Fin 3) → ℝ) {η : ℝ} (hη : 0 < η)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    electronStructureAmplitude (fun i ↦ fSpec (species i)) r q =
      ∑ s : S, ((fSpec s q / gaussianSmearingFormFactor η q : ℝ) : ℂ) *
        spatialFourierTransform (speciesSmearedDensity η species s r) q := by
  have hfη : (gaussianSmearingFormFactor η q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gaussianSmearingFormFactor_pos η q).ne'
  have hterm : ∀ s : S,
      ((fSpec s q / gaussianSmearingFormFactor η q : ℝ) : ℂ) *
          spatialFourierTransform (speciesSmearedDensity η species s r) q =
        ∑ i : Fin N,
          if species i = s then
            (fSpec s q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r i)))
          else 0 := fun s ↦ by
    rw [spatialFourierTransform_speciesSmearedDensity hη species s r q, Complex.ofReal_div]
    have hcancel :
        ((fSpec s q : ℂ) / (gaussianSmearingFormFactor η q : ℂ)) *
            ((gaussianSmearingFormFactor η q : ℂ) *
              ∑ i : Fin N,
                if species i = s then Complex.exp (-Complex.I * ↑(inner ℝ q (r i))) else 0) =
          (fSpec s q : ℂ) *
            ∑ i : Fin N,
              if species i = s then Complex.exp (-Complex.I * ↑(inner ℝ q (r i))) else 0 := by
      field_simp [hfη]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : species i = s <;> simp [hi]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_comm, electronStructureAmplitude_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsingle :
      (∑ s : S, if species i = s then
          (fSpec s q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r i)))
        else 0) =
        (fSpec (species i) q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r i))) := by
    rw [Finset.sum_eq_single (species i) (fun s _ hs ↦ ite_eq_right fun h0 ↦ hs h0.symm)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  exact hsingle.symm

/-- Two-time atomic cross-amplitude deconvolution identity (`η > 0`). -/
theorem crossAmplitude_atomic_eq_smearedAtomicDensity {N : ℕ} {η : ℝ} (hη : 0 < η)
    (r₁ r₂ : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    (1 / (N : ℂ)) *
        (atomicStructureAmplitude r₁ q * starRingEnd ℂ (atomicStructureAmplitude r₂ q)) =
      (1 / (((N : ℝ) * gaussianSmearingFormFactor η q ^ 2 : ℝ) : ℂ)) *
        (spatialFourierTransform (smearedAtomicDensity η r₁) q *
          starRingEnd ℂ (spatialFourierTransform (smearedAtomicDensity η r₂) q)) := by
  have hfη : (gaussianSmearingFormFactor η q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gaussianSmearingFormFactor_pos η q).ne'
  rw [spatialFourierTransform_smearedAtomicDensity hη r₁ q,
    spatialFourierTransform_smearedAtomicDensity hη r₂ q, map_mul, Complex.conj_ofReal]
  push_cast; field_simp [hfη]

/-- Two-time electronic intermediate-scattering cross-amplitude deconvolution identity for `N > 0`,
`η > 0`, and common nonzero form factor `f₀ ≠ 0`. -/
theorem crossAmplitude_electron_eq_smearedAtomicDensity {N : ℕ} {η f₀ : ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hN : 0 < N) (hη : 0 < η) (hf₀ : f₀ ≠ 0)
    (r₁ r₂ : Fin N → EuclideanSpace ℝ (Fin 3)) (hf : ∀ j : Fin N, f j q = f₀) :
    (electronStructureAmplitude f r₁ q * starRingEnd ℂ (electronStructureAmplitude f r₂ q)) /
        (formFactorSqSum f q : ℂ) =
      (1 / (((N : ℝ) * gaussianSmearingFormFactor η q ^ 2 : ℝ) : ℂ)) *
        (spatialFourierTransform (smearedAtomicDensity η r₁) q *
          starRingEnd ℂ (spatialFourierTransform (smearedAtomicDensity η r₂) q)) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hf₀_ne : (f₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf₀
  have hden : (formFactorSqSum f q : ℂ) = (N : ℂ) * (f₀ : ℂ) ^ 2 := by
    rw [formFactorSqSum_def]; simp [hf]
  rw [← crossAmplitude_atomic_eq_smearedAtomicDensity hη r₁ r₂ q,
    electronStructureAmplitude_const r₁ hf, electronStructureAmplitude_const r₂ hf, map_mul,
    Complex.conj_ofReal, hden]
  field_simp [hN_ne, hf₀_ne]

/-- Complex-conjugate deconvolution formula for `pureStructureFactor` (`η > 0`). -/
theorem ofReal_pureStructureFactor_eq_smearedAtomicDensity {N : ℕ} {η : ℝ} (hη : 0 < η)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    (pureStructureFactor r q : ℂ) =
      (1 / (((N : ℝ) * gaussianSmearingFormFactor η q ^ 2 : ℝ) : ℂ)) *
        (spatialFourierTransform (smearedAtomicDensity η r) q *
          starRingEnd ℂ (spatialFourierTransform (smearedAtomicDensity η r) q)) := by
  rw [ofReal_pureStructureFactor_eq_mul_conj,
    crossAmplitude_atomic_eq_smearedAtomicDensity hη r r q]

/-- Real norm-squared deconvolution formula for `pureStructureFactor` (`η > 0`):
$\tilde{S}(\bm{q}) = \lvert p^\eta(\bm{q}) \rvert^2 / (N\,f^\eta(\bm{q})^2)$. -/
theorem pureStructureFactor_eq_smearedAtomicDensity {N : ℕ} {η : ℝ} (hη : 0 < η)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    pureStructureFactor r q =
      ‖spatialFourierTransform (smearedAtomicDensity η r) q‖ ^ 2 /
        ((N : ℝ) * gaussianSmearingFormFactor η q ^ 2) := by
  have hfη : gaussianSmearingFormFactor η q ≠ 0 := (gaussianSmearingFormFactor_pos η q).ne'
  rw [pureStructureFactor_def, spatialFourierTransform_smearedAtomicDensity hη, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (gaussianSmearingFormFactor_pos η q).le, mul_pow]
  field_simp [hfη]

/-- Complex-conjugate deconvolution formula for `scatteringIntensity` (`η > 0`). -/
theorem ofReal_scatteringIntensity_eq_smearedAtomicDensity {N : ℕ} {η f₀ : ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hη : 0 < η) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hf : ∀ i : Fin N, f i q = f₀) :
    (scatteringIntensity f r q : ℂ) =
      ((f₀ ^ 2 / gaussianSmearingFormFactor η q ^ 2 : ℝ) : ℂ) *
        (spatialFourierTransform (smearedAtomicDensity η r) q *
          starRingEnd ℂ (spatialFourierTransform (smearedAtomicDensity η r) q)) := by
  rw [ofReal_scatteringIntensity_eq_mul_conj,
    electronStructureAmplitude_eq_smearedAtomicDensity hη r hf, map_mul, Complex.conj_ofReal]
  push_cast; ring

/-- Real norm-squared deconvolution formula for `scatteringIntensity` (`η > 0`):
$I(\bm{q}) = (f_0^2 / f^\eta(\bm{q})^2)\,\lvert p^\eta(\bm{q}) \rvert^2$. -/
theorem scatteringIntensity_eq_smearedAtomicDensity {N : ℕ} {η f₀ : ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hη : 0 < η) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hf : ∀ i : Fin N, f i q = f₀) :
    scatteringIntensity f r q =
      (f₀ ^ 2 / gaussianSmearingFormFactor η q ^ 2) *
        ‖spatialFourierTransform (smearedAtomicDensity η r) q‖ ^ 2 := by
  have h := congrArg Complex.re (ofReal_scatteringIntensity_eq_smearedAtomicDensity hη r hf)
  rw [Complex.ofReal_re, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re] at h
  exact h

/-! ### 2. PME Cubic Truncation Exponential Error Bounds -/

/-- Particle-Mesh-Ewald (PME) cubically truncated 3D Gaussian smearing kernel supported on the
$\ell^\infty$ cube $\{x \in \mathbb{R}^3 \mid \forall \mu,\; |x_\mu| \le R\}$. -/
noncomputable def truncatedGaussianSmearingKernel (η R : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ∀ μ : Fin 3, |x μ| ≤ R then gaussianSmearingKernel η x else 0

theorem truncatedGaussianSmearingKernel_def (η R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    truncatedGaussianSmearingKernel η R x =
      if ∀ μ : Fin 3, |x μ| ≤ R then gaussianSmearingKernel η x else 0 := by
  unfold truncatedGaussianSmearingKernel; rfl

@[simp]
theorem truncatedGaussianSmearingKernel_of_le (η R : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ μ : Fin 3, |x μ| ≤ R) :
    truncatedGaussianSmearingKernel η R x = gaussianSmearingKernel η x := by
  rw [truncatedGaussianSmearingKernel_def, ite_eq_left_iff]; exact fun h ↦ absurd hx h

@[simp]
theorem truncatedGaussianSmearingKernel_of_not_le (η R : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ¬ ∀ μ : Fin 3, |x μ| ≤ R) :
    truncatedGaussianSmearingKernel η R x = 0 := by
  rw [truncatedGaussianSmearingKernel_def, ite_eq_right_iff]; exact fun h ↦ absurd h hx

private lemma measurableSet_cube (R : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | ∀ μ : Fin 3, |x μ| ≤ R} := by
  rw [show {x : EuclideanSpace ℝ (Fin 3) | ∀ μ : Fin 3, |x μ| ≤ R} =
      ⋂ μ : Fin 3, {x : EuclideanSpace ℝ (Fin 3) | |x μ| ≤ R} by ext x; simp]
  exact MeasurableSet.iInter fun μ ↦
    (isClosed_le (PiLp.continuous_apply 2 _ μ).abs continuous_const).measurableSet

/-- For `η > 0`, `truncatedGaussianSmearingKernel η R` is Bochner-integrable over $\mathbb{R}^3$. -/
theorem integrable_truncatedGaussianSmearingKernel {η : ℝ} (hη : 0 < η) (R : ℝ) :
    Integrable (truncatedGaussianSmearingKernel η R) := by
  have heq : truncatedGaussianSmearingKernel η R =
      {x : EuclideanSpace ℝ (Fin 3) | ∀ μ : Fin 3, |x μ| ≤ R}.indicator
        (gaussianSmearingKernel η) := by
    ext x; rw [truncatedGaussianSmearingKernel_def, Set.indicator_apply]; rfl
  rw [heq]; exact (integrable_gaussianSmearingKernel hη).indicator (measurableSet_cube R)

/-- PME cubically truncated smeared atomic density field
$\rho^{\eta,R}(\bm{r}) = \sum_{i=1}^{N} G_{\eta,R}(\bm{r} - \bm{r}_i)$. -/
noncomputable def truncatedSmearedAtomicDensity {N : ℕ} (η R : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin N, truncatedGaussianSmearingKernel η R (x - r i)

theorem truncatedSmearedAtomicDensity_def {N : ℕ} (η R : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    truncatedSmearedAtomicDensity η R r x =
      ∑ i : Fin N, truncatedGaussianSmearingKernel η R (x - r i) := by
  unfold truncatedSmearedAtomicDensity; rfl

/-- For `η > 0`, `truncatedSmearedAtomicDensity η R r` is Bochner-integrable over $\mathbb{R}^3$. -/
theorem integrable_truncatedSmearedAtomicDensity {N : ℕ} {η : ℝ} (hη : 0 < η) (R : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Integrable (truncatedSmearedAtomicDensity η R r) := by
  have heq : truncatedSmearedAtomicDensity η R r =
      totalElectronDensity (fun _ ↦ truncatedGaussianSmearingKernel η R) r := by
    ext x; rw [truncatedSmearedAtomicDensity_def, totalElectronDensity_def]
  rw [heq]
  exact integrable_totalElectronDensity r fun _ ↦ integrable_truncatedGaussianSmearingKernel hη R

/-- Pointwise exterior Gaussian decay bound outside the $\ell^\infty$ cutoff cube (`η > 0`,
`R ≥ 0`). -/
theorem gaussianSmearingKernel_le_of_not_forall_abs_le {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ¬ ∀ μ : Fin 3, |x μ| ≤ R) :
    gaussianSmearingKernel η x ≤
      (1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3 * Real.exp (-R ^ 2 / (2 * η ^ 2)) := by
  push Not at hx; obtain ⟨μ, hμ⟩ := hx
  have hnorm_ge : R ≤ ‖x‖ :=
    hμ.le.trans ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x μ))
  have hsq : R ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hnorm_ge
  have hexp_le : -‖x‖ ^ 2 / (2 * η ^ 2) ≤ -R ^ 2 / (2 * η ^ 2) :=
    div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  rw [gaussianSmearingKernel_def]; gcongr

private noncomputable def gaussian1D (η u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * η)⁻¹ * Real.exp (-u ^ 2 / (2 * η ^ 2))

private lemma gaussian1D_pos {η : ℝ} (hη : 0 < η) (u : ℝ) : 0 < gaussian1D η u := by
  rw [gaussian1D]; positivity

private lemma integrable_gaussian1D {η : ℝ} (hη : 0 < η) : Integrable (gaussian1D η) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < (2 * η ^ 2)⁻¹)).const_mul
    (Real.sqrt (2 * Real.pi) * η)⁻¹).congr (ae_of_all _ fun u ↦ ?_)
  dsimp only [gaussian1D]; congr 2; ring

private lemma integral_gaussian1D {η : ℝ} (hη : 0 < η) : ∫ u : ℝ, gaussian1D η u = 1 := by
  have hs_ne : Real.sqrt (2 * Real.pi) * η ≠ 0 := by positivity
  have hrew : gaussian1D η = fun u : ℝ ↦
      (Real.sqrt (2 * Real.pi) * η)⁻¹ * Real.exp (-(2 * η ^ 2)⁻¹ * u ^ 2) := by
    ext u; rw [gaussian1D]; congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian, div_inv_eq_mul]
  have hsqrt : Real.sqrt (Real.pi * (2 * η ^ 2)) = Real.sqrt (2 * Real.pi) * η := by
    rw [show Real.pi * (2 * η ^ 2) = (2 * Real.pi) * η ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hη.le]
  rw [hsqrt, inv_mul_cancel₀ hs_ne]

private lemma gaussian1D_indicator_tail_le {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R) (u : ℝ) :
    {w : ℝ | R < |w|}.indicator (gaussian1D η) u ≤
      Real.exp (-R ^ 2 / (2 * η ^ 2)) * (gaussian1D η (u - R) + gaussian1D η (u + R)) := by
  have hden : 0 < 2 * η ^ 2 := by positivity
  have hc : 0 < (Real.sqrt (2 * Real.pi) * η)⁻¹ := by positivity
  rw [Set.indicator_apply]
  split_ifs with hu
  · rw [Set.mem_ofPred_eq, lt_abs] at hu
    rcases hu with huR | huR
    · have hexp : -u ^ 2 / (2 * η ^ 2) ≤
          -R ^ 2 / (2 * η ^ 2) + -(u - R) ^ 2 / (2 * η ^ 2) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) hden.le
      have hle1 : gaussian1D η u ≤ Real.exp (-R ^ 2 / (2 * η ^ 2)) * gaussian1D η (u - R) := by
        rw [gaussian1D, gaussian1D, ← mul_left_comm, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hc.le
      linarith [mul_nonneg (Real.exp_pos (-R ^ 2 / (2 * η ^ 2))).le (gaussian1D_pos hη (u + R)).le]
    · have hexp : -u ^ 2 / (2 * η ^ 2) ≤
          -R ^ 2 / (2 * η ^ 2) + -(u + R) ^ 2 / (2 * η ^ 2) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) hden.le
      have hle2 : gaussian1D η u ≤ Real.exp (-R ^ 2 / (2 * η ^ 2)) * gaussian1D η (u + R) := by
        rw [gaussian1D, gaussian1D, ← mul_left_comm, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hc.le
      linarith [mul_nonneg (Real.exp_pos (-R ^ 2 / (2 * η ^ 2))).le (gaussian1D_pos hη (u - R)).le]
  · exact mul_nonneg (Real.exp_pos _).le
      (add_nonneg (gaussian1D_pos hη (u - R)).le (gaussian1D_pos hη (u + R)).le)

private lemma integral_gaussian1D_tail_le {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R) :
    ∫ u : ℝ, {w : ℝ | R < |w|}.indicator (gaussian1D η) u ≤
      2 * Real.exp (-R ^ 2 / (2 * η ^ 2)) := by
  have hmeas : MeasurableSet {w : ℝ | R < |w|} :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ R) continuous_abs).measurableSet
  have hint_lhs : Integrable ({w : ℝ | R < |w|}.indicator (gaussian1D η)) :=
    (integrable_gaussian1D hη).indicator hmeas
  have hint_sub := (integrable_gaussian1D hη).comp_sub_right R
  have hint_add := (integrable_gaussian1D hη).comp_add_right R
  calc (∫ u : ℝ, {w : ℝ | R < |w|}.indicator (gaussian1D η) u)
      ≤ ∫ u : ℝ, Real.exp (-R ^ 2 / (2 * η ^ 2)) *
          (gaussian1D η (u - R) + gaussian1D η (u + R)) :=
        integral_mono hint_lhs ((hint_sub.add hint_add).const_mul _)
          (gaussian1D_indicator_tail_le hη hR)
    _ = 2 * Real.exp (-R ^ 2 / (2 * η ^ 2)) := by
        rw [integral_const_mul, integral_add hint_sub hint_add,
          integral_sub_right_eq_self (gaussian1D η) R,
          integral_add_right_eq_self (gaussian1D η) R, integral_gaussian1D hη]; ring

private lemma gaussianSmearingKernel_toLp_eq_prod (η : ℝ) (v : Fin 3 → ℝ) :
    gaussianSmearingKernel η (WithLp.toLp 2 v) = ∏ ν : Fin 3, gaussian1D η (v ν) := by
  rw [gaussianSmearingKernel_def]
  simp only [gaussian1D, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_div, ← Real.exp_sum]
  congr 2; rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, neg_div, Finset.sum_neg_distrib, Finset.sum_div]

/-- $L^1$ cubic truncation error bound for `gaussianSmearingKernel` (`η > 0`, `R ≥ 0`):
$\int_{\mathbb{R}^3} \lvert G_\eta(\bm{x}) - G_{\eta,R}(\bm{x}) \rvert\,\mathrm{d}^3\bm{x}
  \le 6\,\exp(-R^2 / (2\eta^2))$. -/
theorem integral_abs_gaussianSmearingKernel_sub_le {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        |gaussianSmearingKernel η x - truncatedGaussianSmearingKernel η R x| ≤
      6 * Real.exp (-R ^ 2 / (2 * η ^ 2)) := by
  have hmeas1 : MeasurableSet {w : ℝ | R < |w|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  let f : Fin 3 → Fin 3 → ℝ → ℝ :=
    fun μ ν u ↦ if ν = μ then {w : ℝ | R < |w|}.indicator (gaussian1D η) u else gaussian1D η u
  have hf_nonneg : ∀ μ ν u, 0 ≤ f μ ν u := fun μ ν u ↦ by
    dsimp only [f]; split_ifs
    · exact Set.indicator_nonneg (fun w _ ↦ (gaussian1D_pos hη w).le) u
    · exact (gaussian1D_pos hη u).le
  have hf_int1 : ∀ μ ν, Integrable (f μ ν) := fun μ ν ↦ by
    dsimp only [f]; split_ifs <;>
      [exact (integrable_gaussian1D hη).indicator hmeas1; exact integrable_gaussian1D hη]
  have hf_prod_int : ∀ μ : Fin 3, Integrable (fun v : Fin 3 → ℝ ↦ ∏ ν : Fin 3, f μ ν (v ν)) :=
    fun μ ↦ Integrable.fintype_prod (f := f μ) (hf_int1 μ)
  have hint_lhs : Integrable (fun v : Fin 3 → ℝ ↦
      |gaussianSmearingKernel η (WithLp.toLp 2 v) -
        truncatedGaussianSmearingKernel η R (WithLp.toLp 2 v)|) :=
    ((PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr
      (((integrable_gaussianSmearingKernel hη).sub
        (integrable_truncatedGaussianSmearingKernel hη R)).abs)
  have hdom : ∀ v : Fin 3 → ℝ,
      |gaussianSmearingKernel η (WithLp.toLp 2 v) -
          truncatedGaussianSmearingKernel η R (WithLp.toLp 2 v)| ≤
        ∑ μ : Fin 3, ∏ ν : Fin 3, f μ ν (v ν) := by
    intro v
    by_cases hv : ∀ μ : Fin 3, |(WithLp.toLp 2 v) μ| ≤ R
    · rw [truncatedGaussianSmearingKernel_of_le η R hv, sub_self, abs_zero]
      exact Finset.sum_nonneg fun μ _ ↦ Finset.prod_nonneg fun ν _ ↦ hf_nonneg μ ν (v ν)
    · rw [truncatedGaussianSmearingKernel_of_not_le η R hv, sub_zero,
        abs_of_pos (gaussianSmearingKernel_pos hη _), gaussianSmearingKernel_toLp_eq_prod]
      push Not at hv; obtain ⟨μ₀, hμ₀⟩ := hv
      have hterm : (∏ ν : Fin 3, gaussian1D η (v ν)) = ∏ ν : Fin 3, f μ₀ ν (v ν) :=
        Finset.prod_congr rfl fun ν _ ↦ by
          dsimp only [f]; split_ifs with hν
          · subst hν; exact (Set.indicator_of_mem (by simpa using hμ₀) (gaussian1D η)).symm
          · rfl
      rw [hterm]
      exact Finset.single_le_sum (fun μ _ ↦ Finset.prod_nonneg fun ν _ ↦ hf_nonneg μ ν (v ν))
        (Finset.mem_univ μ₀)
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  calc (∫ v : Fin 3 → ℝ, |gaussianSmearingKernel η (WithLp.toLp 2 v) -
          truncatedGaussianSmearingKernel η R (WithLp.toLp 2 v)|)
      ≤ ∫ v : Fin 3 → ℝ, ∑ μ : Fin 3, ∏ ν : Fin 3, f μ ν (v ν) :=
        integral_mono hint_lhs (integrable_finsetSum Finset.univ fun μ _ ↦ hf_prod_int μ) hdom
    _ = ∑ μ : Fin 3, ∫ v : Fin 3 → ℝ, ∏ ν : Fin 3, f μ ν (v ν) :=
        integral_finsetSum Finset.univ fun μ _ ↦ hf_prod_int μ
    _ = ∑ μ : Fin 3, ∏ ν : Fin 3, ∫ u : ℝ, f μ ν u :=
        Finset.sum_congr rfl fun μ _ ↦ integral_fintype_prod_volume_eq_prod (f := f μ)
    _ ≤ ∑ _μ : Fin 3, 2 * Real.exp (-R ^ 2 / (2 * η ^ 2)) := by
        refine Finset.sum_le_sum fun μ _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ)]
        have herase : ∏ ν ∈ Finset.univ.erase μ, ∫ u : ℝ, f μ ν u = 1 :=
          Finset.prod_eq_one fun ν hν ↦ by
            simp [f, Finset.ne_of_mem_erase hν, integral_gaussian1D hη]
        rw [herase, mul_one]; simpa [f] using integral_gaussian1D_tail_le hη hR
    _ = 6 * Real.exp (-R ^ 2 / (2 * η ^ 2)) := by simp; ring

/-- $L^1$ error bound between `smearedAtomicDensity η r` and `truncatedSmearedAtomicDensity η R r`
(`η > 0`, `R ≥ 0`). -/
theorem integral_abs_smearedAtomicDensity_sub_le {N : ℕ} {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        |smearedAtomicDensity η r x - truncatedSmearedAtomicDensity η R r x| ≤
      6 * (N : ℝ) * Real.exp (-R ^ 2 / (2 * η ^ 2)) := by
  let diff1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y ↦ |gaussianSmearingKernel η y - truncatedGaussianSmearingKernel η R y|
  have hdiff1_int : Integrable diff1 :=
    ((integrable_gaussianSmearingKernel hη).sub
      (integrable_truncatedGaussianSmearingKernel hη R)).abs
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      |smearedAtomicDensity η r x - truncatedSmearedAtomicDensity η R r x|) :=
    ((integrable_smearedAtomicDensity hη r).sub
      (integrable_truncatedSmearedAtomicDensity hη R r)).abs
  have hdom : ∀ x : EuclideanSpace ℝ (Fin 3),
      |smearedAtomicDensity η r x - truncatedSmearedAtomicDensity η R r x| ≤
        ∑ i : Fin N, diff1 (x - r i) := fun x ↦ by
    rw [smearedAtomicDensity_def, truncatedSmearedAtomicDensity_def, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc (∫ x : EuclideanSpace ℝ (Fin 3),
          |smearedAtomicDensity η r x - truncatedSmearedAtomicDensity η R r x|)
      ≤ ∫ x : EuclideanSpace ℝ (Fin 3), ∑ i : Fin N, diff1 (x - r i) :=
        integral_mono hint_lhs
          (integrable_finsetSum Finset.univ fun i _ ↦ hdiff1_int.comp_sub_right (r i)) hdom
    _ = ∑ i : Fin N, ∫ x : EuclideanSpace ℝ (Fin 3), diff1 (x - r i) :=
        integral_finsetSum Finset.univ fun i _ ↦ hdiff1_int.comp_sub_right (r i)
    _ ≤ ∑ _i : Fin N, 6 * Real.exp (-R ^ 2 / (2 * η ^ 2)) := Finset.sum_le_sum fun i _ ↦ by
        rw [integral_sub_right_eq_self diff1 (r i)]
        exact integral_abs_gaussianSmearingKernel_sub_le hη hR
    _ = 6 * (N : ℝ) * Real.exp (-R ^ 2 / (2 * η ^ 2)) := by simp; ring

private lemma norm_exp_neg_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (-Complex.I * ↑θ)‖ = 1 := by
  rw [show -Complex.I * ↑θ = ↑(-θ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_fourier_mul_of_integrable
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Integrable g) (q : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (g x : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x))) := by
  refine Integrable.mono hg (hg.ofReal.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with x
  rw [norm_mul, Complex.norm_real, norm_exp_neg_I_mul_ofReal, mul_one]

/-- Uniform reciprocal-space Fourier truncation bound for PME cubic cutoff (`η > 0`, `R ≥ 0`):
$\lvert p^\eta(\bm{q}) - p^{\eta,R}(\bm{q}) \rvert \le 6 N \exp(-R^2 / (2\eta^2))$. -/
theorem norm_spatialFourierTransform_smearedAtomicDensity_sub_le {N : ℕ} {η R : ℝ}
    (hη : 0 < η) (hR : 0 ≤ R) (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) :
    ‖spatialFourierTransform (smearedAtomicDensity η r) q -
        spatialFourierTransform (truncatedSmearedAtomicDensity η R r) q‖ ≤
      6 * (N : ℝ) * Real.exp (-R ^ 2 / (2 * η ^ 2)) := by
  have hint1 := integrable_fourier_mul_of_integrable (integrable_smearedAtomicDensity hη r) q
  have hint2 :=
    integrable_fourier_mul_of_integrable (integrable_truncatedSmearedAtomicDensity hη R r) q
  have hsub :
      spatialFourierTransform (smearedAtomicDensity η r) q -
          spatialFourierTransform (truncatedSmearedAtomicDensity η R r) q =
        ∫ x : EuclideanSpace ℝ (Fin 3),
          ((smearedAtomicDensity η r x - truncatedSmearedAtomicDensity η R r x : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ↑(inner ℝ q x)) := by
    rw [spatialFourierTransform_def, spatialFourierTransform_def, ← integral_sub hint1 hint2]
    congr 1 with x; push_cast; ring
  rw [hsub]; calc ‖∫ x : EuclideanSpace ℝ (Fin 3),
          ((smearedAtomicDensity η r x - truncatedSmearedAtomicDensity η R r x : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ↑(inner ℝ q x))‖
      ≤ ∫ x : EuclideanSpace ℝ (Fin 3),
          ‖((smearedAtomicDensity η r x - truncatedSmearedAtomicDensity η R r x : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ↑(inner ℝ q x))‖ := norm_integral_le_integral_norm _
    _ = ∫ x : EuclideanSpace ℝ (Fin 3),
          |smearedAtomicDensity η r x - truncatedSmearedAtomicDensity η R r x| := by
        congr 1 with x
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_I_mul_ofReal, mul_one]
    _ ≤ 6 * (N : ℝ) * Real.exp (-R ^ 2 / (2 * η ^ 2)) :=
        integral_abs_smearedAtomicDensity_sub_le hη hR r

end Papers.arxiv_2204_13241

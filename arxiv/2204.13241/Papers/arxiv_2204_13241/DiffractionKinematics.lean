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

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2204_13241.Defs

import Mathlib.Analysis.Fourier.Inversion

/-!
# Elastic X-Ray Diffraction Kinematics, Form Factors, and 3D Fourier Inversion

Formalization (under standard Lean axioms) of elastic X-ray diffraction geometry, Gaussian-sum
atomic form factors, single- and multi-species structure amplitudes, instantaneous scattering
intensity, Dirac atomic number density, and continuous 3D spatial Fourier inversion in
`namespace Papers.arxiv_2204_13241` from Mohanty, Cooper, Wang, Liang, and Cai,
*Computational Approaches to Model X-ray Photon Correlation Spectroscopy from Molecular Dynamics*,
`arXiv:2204.13241v2` (`XPCS_paper.tex`, Sections 2.1--2.2).

## Main declarations

- **Section 2.1 — Kinematics & form factors**: `wavevectorTransfer_self`,
  `wavevectorTransfer_zero_left`, `wavevectorTransfer_zero_right`, `neg_wavevectorTransfer`,
  `IsElasticScattering.symm`, `norm_wavevectorTransfer_sq_of_isElasticScattering`,
  `norm_wavevectorTransfer_le_of_isElasticScattering`,
  `norm_wavevectorTransfer_eq_four_pi_div_mul_sin`,
  `norm_wavevectorTransfer_eq_four_pi_div_mul_sin_angle`, `gaussianSumFormFactor_zero`,
  `gaussianSumFormFactor_neg`, `gaussianSumFormFactor_eq_of_norm_eq`,
  `gaussianSumFormFactor_linearIsometryEquiv`, `gaussianSumFormFactor_nonneg`,
  `gaussianSumFormFactor_pos`.
- **Sections 2.1–2.2 — Structure amplitudes & intensity**: `atomicStructureAmplitude_zero`,
  `star_atomicStructureAmplitude`, `electronStructureAmplitude_zero`,
  `star_electronStructureAmplitude`, `electronStructureAmplitude_const`,
  `scatteringIntensity_eq_norm_sq`, `ofReal_scatteringIntensity_eq_mul_conj`,
  `ofReal_scatteringIntensity_eq_double_sum`, `scatteringIntensity_eq_sum_cos`,
  `scatteringIntensity_nonneg`, `scatteringIntensity_zero`.
- **Section 2.2 — Dirac density, 3D Fourier inversion & electron density**: `atomicDensityMeasure`,
  `atomicDensityMeasure_def`, `atomicDensityMeasure_univ`,
  `integral_atomicDensityMeasure_fourier`, `spatialFourierTransform_zero`,
  `inverseSpatialFourierTransform_zero`, `spatialFourierTransform_eq_integral_cos_of_even`,
  `im_spatialFourierTransform_eq_zero_of_even`,
  `inverseSpatialFourierTransform_spatialFourierTransform`,
  `eq_inverseSpatialFourierTransform_of_formFactor`,
  `spatialFourierTransform_inverseSpatialFourierTransform`, `totalElectronDensity_zero_fn`,
  `integrable_totalElectronDensity`, `spatialFourierTransform_totalElectronDensity`,
  `spatialFourierTransform_totalElectronDensity_of_inverseFourier`.
-/

public section

namespace Papers.arxiv_2204_13241

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

/-! ### 1. Elastic X-Ray Diffraction Kinematics and Gaussian-Sum Form Factors -/

/-- Forward scattering with identical incoming and outgoing wavevectors has zero wavevector
transfer. -/
@[simp]
theorem wavevectorTransfer_self (k : EuclideanSpace ℝ (Fin 3)) : wavevectorTransfer k k = 0 := by
  rw [wavevectorTransfer_def, sub_self]

/-- Wavevector transfer from the zero incoming wavevector equals `kf`. -/
@[simp]
theorem wavevectorTransfer_zero_left (kf : EuclideanSpace ℝ (Fin 3)) :
    wavevectorTransfer 0 kf = kf := by
  rw [wavevectorTransfer_def, sub_zero]

/-- Wavevector transfer to the zero outgoing wavevector equals `-ki`. -/
@[simp]
theorem wavevectorTransfer_zero_right (ki : EuclideanSpace ℝ (Fin 3)) :
    wavevectorTransfer ki 0 = -ki := by
  rw [wavevectorTransfer_def, zero_sub]

/-- Negating `wavevectorTransfer` swaps the incoming and outgoing wavevectors. -/
@[simp]
theorem neg_wavevectorTransfer (ki kf : EuclideanSpace ℝ (Fin 3)) :
    -wavevectorTransfer ki kf = wavevectorTransfer kf ki := by
  rw [wavevectorTransfer_def, wavevectorTransfer_def, neg_sub]

/-- Elastic scattering is symmetric under exchanging the incoming and outgoing wavevectors. -/
theorem IsElasticScattering.symm {wavelength : ℝ} {ki kf : EuclideanSpace ℝ (Fin 3)}
    (h : IsElasticScattering wavelength ki kf) : IsElasticScattering wavelength kf ki := by
  rw [isElasticScattering_iff] at h ⊢
  exact ⟨h.1, h.2.2, h.2.1⟩

/-- Under elastic scattering of X-rays of wavelength `wavelength`, the squared norm of the
wavevector transfer is $2(2\pi / \lambda)^2 - 2\,\bm{k}_{\mathrm{i}}\cdot\bm{k}_{\mathrm{f}}$. -/
theorem norm_wavevectorTransfer_sq_of_isElasticScattering {wavelength : ℝ}
    {ki kf : EuclideanSpace ℝ (Fin 3)} (h : IsElasticScattering wavelength ki kf) :
    ‖wavevectorTransfer ki kf‖ ^ 2 =
      2 * (2 * Real.pi / wavelength) ^ 2 - 2 * inner ℝ ki kf := by
  rw [isElasticScattering_iff] at h
  rw [wavevectorTransfer_def, norm_sub_sq_real, h.2.1, h.2.2, real_inner_comm]
  ring

/-- Ewald sphere bound: under elastic X-ray scattering at wavelength `wavelength`, the magnitude
of the wavevector transfer never exceeds $4\pi / \lambda$. -/
theorem norm_wavevectorTransfer_le_of_isElasticScattering {wavelength : ℝ}
    {ki kf : EuclideanSpace ℝ (Fin 3)} (h : IsElasticScattering wavelength ki kf) :
    ‖wavevectorTransfer ki kf‖ ≤ 4 * Real.pi / wavelength := by
  rw [isElasticScattering_iff] at h
  calc
    ‖wavevectorTransfer ki kf‖ ≤ ‖kf‖ + ‖ki‖ := by
      rw [wavevectorTransfer_def]; exact norm_sub_le kf ki
    _ = 2 * Real.pi / wavelength + 2 * Real.pi / wavelength := by rw [h.2.1, h.2.2]
    _ = 4 * Real.pi / wavelength := by ring

/-- Under elastic X-ray scattering at wavelength `wavelength` with scattering angle
$\theta \in [0, \pi]$ satisfying
$\bm{k}_{\mathrm{i}}\cdot\bm{k}_{\mathrm{f}} = (2\pi / \lambda)^2 \cos\theta$, the wavevector
transfer magnitude is $|\bm{q}| = (4\pi / \lambda)\sin(\theta / 2)$. -/
theorem norm_wavevectorTransfer_eq_four_pi_div_mul_sin {wavelength θ : ℝ}
    {ki kf : EuclideanSpace ℝ (Fin 3)} (h : IsElasticScattering wavelength ki kf)
    (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hinner : inner ℝ ki kf = (2 * Real.pi / wavelength) ^ 2 * Real.cos θ) :
    ‖wavevectorTransfer ki kf‖ = (4 * Real.pi / wavelength) * Real.sin (θ / 2) := by
  have hwl : 0 < wavelength := (isElasticScattering_iff.mp h).1
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hrhs_nonneg : 0 ≤ (4 * Real.pi / wavelength) * Real.sin (θ / 2) :=
    mul_nonneg (by positivity) hsin_nonneg
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have htwo : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [htwo]
    rw [Real.cos_two_mul', Real.cos_sq']; ring
  have hsq :
      ‖wavevectorTransfer ki kf‖ ^ 2 = ((4 * Real.pi / wavelength) * Real.sin (θ / 2)) ^ 2 := by
    rw [norm_wavevectorTransfer_sq_of_isElasticScattering h, hinner, hcos]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq

/-- Scattering-angle formula in terms of Mathlib's unoriented Euclidean angle
`InnerProductGeometry.angle ki kf` for nonzero elastically scattered wavevectors `ki` and `kf`:
$|\bm{q}| = (4\pi / \lambda)\sin(\angle(\bm{k}_{\mathrm{i}}, \bm{k}_{\mathrm{f}}) / 2)$. -/
theorem norm_wavevectorTransfer_eq_four_pi_div_mul_sin_angle {wavelength : ℝ}
    {ki kf : EuclideanSpace ℝ (Fin 3)} (h : IsElasticScattering wavelength ki kf)
    (hki : ki ≠ 0) (hkf : kf ≠ 0) :
    ‖wavevectorTransfer ki kf‖ =
      (4 * Real.pi / wavelength) * Real.sin (InnerProductGeometry.angle ki kf / 2) := by
  have hinner :
      inner ℝ ki kf =
        (2 * Real.pi / wavelength) ^ 2 * Real.cos (InnerProductGeometry.angle ki kf) := by
    have hki_ne : ‖ki‖ ≠ 0 := norm_ne_zero_iff.mpr hki
    have hkf_ne : ‖kf‖ ≠ 0 := norm_ne_zero_iff.mpr hkf
    have hwl : wavelength ≠ 0 := (isElasticScattering_iff.mp h).1.ne'
    rw [InnerProductGeometry.cos_angle ki kf,
      (isElasticScattering_iff.mp h).2.1, (isElasticScattering_iff.mp h).2.2]
    field_simp [hwl]
  exact norm_wavevectorTransfer_eq_four_pi_div_mul_sin h
    (InnerProductGeometry.angle_nonneg ki kf) (InnerProductGeometry.angle_le_pi ki kf) hinner

/-- Forward-scattering value of `gaussianSumFormFactor` at `q = 0`. -/
@[simp]
theorem gaussianSumFormFactor_zero {K : ℕ} (a b : Fin K → ℝ) (c : ℝ) :
    gaussianSumFormFactor a b c 0 = c + ∑ k : Fin K, a k := by
  simp [gaussianSumFormFactor_def]

/-- Inversion symmetry of `gaussianSumFormFactor`. -/
@[simp]
theorem gaussianSumFormFactor_neg {K : ℕ} (a b : Fin K → ℝ) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    gaussianSumFormFactor a b c (-q) = gaussianSumFormFactor a b c q := by
  simp [gaussianSumFormFactor_def]

/-- Radial isotropy of `gaussianSumFormFactor`: wavevectors of equal Euclidean norm have equal
atomic form factor. -/
theorem gaussianSumFormFactor_eq_of_norm_eq {K : ℕ} (a b : Fin K → ℝ) (c : ℝ)
    {q₁ q₂ : EuclideanSpace ℝ (Fin 3)} (hq : ‖q₁‖ = ‖q₂‖) :
    gaussianSumFormFactor a b c q₁ = gaussianSumFormFactor a b c q₂ := by
  simp [gaussianSumFormFactor_def, hq]

/-- Orthogonal invariance of `gaussianSumFormFactor` under linear isometries of $\mathbb{R}^3$. -/
@[simp]
theorem gaussianSumFormFactor_linearIsometryEquiv {K : ℕ} (a b : Fin K → ℝ) (c : ℝ)
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) :
    gaussianSumFormFactor a b c (U q) = gaussianSumFormFactor a b c q :=
  gaussianSumFormFactor_eq_of_norm_eq a b c (U.norm_map q)

/-- A Gaussian-sum atomic form factor with nonnegative baseline `c` and nonnegative weights `a k`
is everywhere nonnegative. -/
theorem gaussianSumFormFactor_nonneg {K : ℕ} {a : Fin K → ℝ} (b : Fin K → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (ha : ∀ k, 0 ≤ a k) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ gaussianSumFormFactor a b c q := by
  rw [gaussianSumFormFactor_def]
  exact add_nonneg hc (Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (Real.exp_pos _).le)

/-- A Gaussian-sum atomic form factor with strictly positive baseline `c` and nonnegative weights
`a k` is everywhere strictly positive. -/
theorem gaussianSumFormFactor_pos {K : ℕ} {a : Fin K → ℝ} (b : Fin K → ℝ) {c : ℝ}
    (hc : 0 < c) (ha : ∀ k, 0 ≤ a k) (q : EuclideanSpace ℝ (Fin 3)) :
    0 < gaussianSumFormFactor a b c q := by
  rw [gaussianSumFormFactor_def]
  exact add_pos_of_pos_of_nonneg hc
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (Real.exp_pos _).le)

/-! ### 2. Structure Amplitudes and Scattering Intensity -/

/-- At zero wavevector transfer, `atomicStructureAmplitude` counts the total number of atoms `N`. -/
@[simp]
theorem atomicStructureAmplitude_zero {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    atomicStructureAmplitude r 0 = (N : ℂ) := by
  simp [atomicStructureAmplitude_def]

/-- Complex conjugate of `atomicStructureAmplitude`. -/
@[simp]
theorem star_atomicStructureAmplitude {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    starRingEnd ℂ (atomicStructureAmplitude r q) =
      ∑ i : Fin N, Complex.exp (Complex.I * ↑(inner ℝ q (r i))) := by
  rw [atomicStructureAmplitude_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.exp_conj]; congr 1; simp

/-- Forward-scattering value of `electronStructureAmplitude` at `q = 0`. -/
@[simp]
theorem electronStructureAmplitude_zero {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    electronStructureAmplitude f r 0 = ∑ i : Fin N, (f i 0 : ℂ) := by
  simp [electronStructureAmplitude_def]

/-- Complex conjugate of `electronStructureAmplitude` for real-valued form factors `f`. -/
@[simp]
theorem star_electronStructureAmplitude {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    starRingEnd ℂ (electronStructureAmplitude f r q) =
      ∑ i : Fin N, (f i q : ℂ) * Complex.exp (Complex.I * ↑(inner ℝ q (r i))) := by
  rw [electronStructureAmplitude_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp

/-- Single-species reduction of `electronStructureAmplitude`: when all atoms have the same form
factor `f₀` at `q`, $p^{\mathrm{e}}(\bm{q}) = f_0\,p(\bm{q})$. -/
theorem electronStructureAmplitude_const {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)} {f₀ : ℝ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hf : ∀ i : Fin N, f i q = f₀) :
    electronStructureAmplitude f r q = (f₀ : ℂ) * atomicStructureAmplitude r q := by
  rw [electronStructureAmplitude_def, atomicStructureAmplitude_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hf i]

private lemma double_sum_phase_eq_mul_conj {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin N, ∑ j : Fin N,
      (f i q : ℂ) * (f j q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j)))) =
      electronStructureAmplitude f r q * starRingEnd ℂ (electronStructureAmplitude f r q) := by
  rw [star_electronStructureAmplitude, electronStructureAmplitude_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j))) =
        Complex.exp (-Complex.I * ↑(inner ℝ q (r i))) *
          Complex.exp (Complex.I * ↑(inner ℝ q (r j))) := by
    rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]; congr 1; ring
  rw [hexp]; ring

/-- Factorization of the diffracted intensity as the squared modulus
$I(\bm{q}) = \lvert p^{\mathrm{e}}(\bm{q}) \rvert^2$ of the electron structure amplitude
(`eq:Iq_pq`). -/
theorem scatteringIntensity_eq_norm_sq {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    scatteringIntensity f r q = ‖electronStructureAmplitude f r q‖ ^ 2 := by
  rw [scatteringIntensity_def, double_sum_phase_eq_mul_conj, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Complex-conjugate product representation
$I(\bm{q}) = p^{\mathrm{e}}(\bm{q})\,p^{\mathrm{e}*}(\bm{q})$ of the diffracted intensity
(`eq:Iq_pq`). -/
theorem ofReal_scatteringIntensity_eq_mul_conj {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    (scatteringIntensity f r q : ℂ) =
      electronStructureAmplitude f r q * starRingEnd ℂ (electronStructureAmplitude f r q) := by
  rw [scatteringIntensity_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj']

/-- Exact complex double-sum identity for `scatteringIntensity`, showing that the imaginary part
of $\sum_{i,j} f_i(\bm{q}) f_j(\bm{q})\,\mathrm{e}^{-\mathrm{i}\,\bm{q}\cdot(\bm{r}_i - \bm{r}_j)}$
vanishes identically. -/
theorem ofReal_scatteringIntensity_eq_double_sum {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    (scatteringIntensity f r q : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N,
        (f i q : ℂ) * (f j q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j))) := by
  rw [ofReal_scatteringIntensity_eq_mul_conj, ← double_sum_phase_eq_mul_conj]

/-- Real cosine-series representation
$$I(\bm{q}) = \sum_{i=1}^{N}\sum_{j=1}^{N}
  f_i(\bm{q}) f_j(\bm{q}) \cos(\bm{q}\cdot(\bm{r}_i - \bm{r}_j))$$
of the diffracted X-ray intensity. -/
theorem scatteringIntensity_eq_sum_cos {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    scatteringIntensity f r q =
      ∑ i : Fin N, ∑ j : Fin N, f i q * f j q * Real.cos (inner ℝ q (r i - r j)) := by
  rw [scatteringIntensity_def]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j))) =
        Complex.exp (↑(-inner ℝ q (r i - r j)) * Complex.I) := by
    congr 1; push_cast; ring
  rw [hexp, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- The diffracted X-ray intensity is everywhere nonnegative. -/
theorem scatteringIntensity_nonneg {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ scatteringIntensity f r q := by
  rw [scatteringIntensity_eq_norm_sq]
  exact sq_nonneg _

/-- Forward-scattering intensity at `q = 0` equals the squared sum of forward form factors. -/
@[simp]
theorem scatteringIntensity_zero {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    scatteringIntensity f r 0 = (∑ i : Fin N, f i 0) ^ 2 := by
  rw [scatteringIntensity_eq_sum_cos]
  simp only [inner_zero_left, Real.cos_zero, mul_one]
  rw [sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-! ### 3. Dirac Atomic Density, Continuous 3D Fourier Inversion, and Electron Density -/

/-- Instantaneous atomic number density measure
$\rho(\bm{r}) = \sum_{i=1}^{N} \delta(\bm{r} - \bm{r}_i)$ supported at the atomic positions `r`
(`eq:atom_density`). -/
noncomputable def atomicDensityMeasure {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  ∑ i : Fin N, Measure.dirac (r i)

/-- Definitional unfolding of `atomicDensityMeasure`. -/
theorem atomicDensityMeasure_def {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    atomicDensityMeasure r = ∑ i : Fin N, Measure.dirac (r i) := by
  unfold atomicDensityMeasure; rfl

/-- Total mass of `atomicDensityMeasure r` over $\mathbb{R}^3$ equals the atom count `N`. -/
@[simp]
theorem atomicDensityMeasure_univ {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    atomicDensityMeasure r Set.univ = (N : ENNReal) := by
  simp [atomicDensityMeasure_def]

/-- Integrating the Fourier phase $\mathrm{e}^{-\mathrm{i}\,\bm{q}\cdot\bm{r}}$ against the Dirac
atomic density measure `atomicDensityMeasure r` recovers `atomicStructureAmplitude r q`. -/
theorem integral_atomicDensityMeasure_fourier {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * ↑(inner ℝ q x)) ∂(atomicDensityMeasure r) =
      atomicStructureAmplitude r q := by
  rw [atomicDensityMeasure_def, atomicStructureAmplitude_def, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun i _ ↦ integral_dirac _ (r i)
  · intro i _
    exact integrable_dirac (by simp)

/-- Evaluation of `spatialFourierTransform` at `q = 0` yields the total spatial integral of `ρ`. -/
@[simp]
theorem spatialFourierTransform_zero (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    spatialFourierTransform ρ 0 = ↑(∫ x : EuclideanSpace ℝ (Fin 3), ρ x) := by
  simp [spatialFourierTransform_def, integral_complex_ofReal]

/-- Evaluation of `inverseSpatialFourierTransform` at the origin `x = 0`. -/
@[simp]
theorem inverseSpatialFourierTransform_zero (F : EuclideanSpace ℝ (Fin 3) → ℂ) :
    inverseSpatialFourierTransform F 0 =
      (1 / (2 * Real.pi) ^ 3 : ℂ) * ∫ q : EuclideanSpace ℝ (Fin 3), F q := by
  simp [inverseSpatialFourierTransform_def]

/-- For an integrable inversion-symmetric density `ρ (-x) = ρ x`, the three-dimensional spatial
Fourier transform reduces to the real cosine integral
$\int_{\mathbb{R}^3} \rho(\bm{r})\cos(\bm{q}\cdot\bm{r})\,\mathrm{d}^3\bm{r}$. -/
theorem spatialFourierTransform_eq_integral_cos_of_even
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : Integrable ρ) (heven : ∀ x, ρ (-x) = ρ x)
    (q : EuclideanSpace ℝ (Fin 3)) :
    spatialFourierTransform ρ q =
      ↑(∫ x : EuclideanSpace ℝ (Fin 3), ρ x * Real.cos (inner ℝ q x)) := by
  have hcos_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ρ x * Real.cos (inner ℝ q x)) :=
    hρ.mono (hρ.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) (Filter.Eventually.of_forall
      fun x ↦ by simpa [Real.norm_eq_abs, abs_mul] using
        mul_le_of_le_one_right (abs_nonneg (ρ x)) (Real.abs_cos_le_one (inner ℝ q x)))
  have hsin_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ρ x * Real.sin (inner ℝ q x)) :=
    hρ.mono (hρ.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) (Filter.Eventually.of_forall
      fun x ↦ by simpa [Real.norm_eq_abs, abs_mul] using
        mul_le_of_le_one_right (abs_nonneg (ρ x)) (Real.abs_sin_le_one (inner ℝ q x)))
  have hsin_zero : (∫ x : EuclideanSpace ℝ (Fin 3), ρ x * Real.sin (inner ℝ q x)) = 0 := by
    have hneg := integral_neg_eq_self (fun x ↦ ρ x * Real.sin (inner ℝ q x)) volume
    have hodd : (∫ x : EuclideanSpace ℝ (Fin 3), ρ (-x) * Real.sin (inner ℝ q (-x))) =
        -(∫ x : EuclideanSpace ℝ (Fin 3), ρ x * Real.sin (inner ℝ q x)) := by
      rw [← integral_neg]; congr 1 with x; rw [heven x, inner_neg_right, Real.sin_neg, mul_neg]
    linarith
  have hexp :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (ρ x : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x))) =
        fun x ↦ ((ρ x * Real.cos (inner ℝ q x) : ℝ) : ℂ) -
          Complex.I * ((ρ x * Real.sin (inner ℝ q x) : ℝ) : ℂ) := by
    ext x
    rw [show -Complex.I * ↑(inner ℝ q x) = ↑(-inner ℝ q x) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [spatialFourierTransform_def, hexp]
  exact (integral_sub hcos_int.ofReal (hsin_int.ofReal.const_mul Complex.I)).trans
    (by
      rw [integral_const_mul, integral_complex_ofReal]
      have hsin_c : (∫ a : EuclideanSpace ℝ (Fin 3), ((ρ a * Real.sin (inner ℝ q a) : ℝ) : ℂ)) =
          ((∫ x : EuclideanSpace ℝ (Fin 3), ρ x * Real.sin (inner ℝ q x) : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hsin_int
      erw [hsin_c, hsin_zero]
      simp)

/-- The spatial Fourier transform of an integrable even density field has vanishing imaginary
part everywhere. -/
theorem im_spatialFourierTransform_eq_zero_of_even
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : Integrable ρ) (heven : ∀ x, ρ (-x) = ρ x)
    (q : EuclideanSpace ℝ (Fin 3)) :
    (spatialFourierTransform ρ q).im = 0 := by
  rw [spatialFourierTransform_eq_integral_cos_of_even hρ heven q, Complex.ofReal_im]

private lemma fourier_ofReal_eq_spatialFourierTransform_smul
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (ρ y : ℂ)) w =
      spatialFourierTransform ρ ((2 * Real.pi) • w) := by
  rw [Real.fourier_eq', spatialFourierTransform_def]
  congr 1 with y
  rw [smul_eq_mul, mul_comm, inner_smul_left, real_inner_comm]
  congr 2
  simp only [conj_trivial, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring

private lemma fourierInv_comp_smul_two_pi (F : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    𝓕⁻ (fun w : EuclideanSpace ℝ (Fin 3) ↦ F ((2 * Real.pi) • w)) x =
      inverseSpatialFourierTransform F x := by
  have htwo_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let H : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun k ↦ F k * Complex.exp (Complex.I * ↑(inner ℝ k x))
  have hrew :
      𝓕⁻ (fun w : EuclideanSpace ℝ (Fin 3) ↦ F ((2 * Real.pi) • w)) x =
        ∫ w : EuclideanSpace ℝ (Fin 3), H ((2 * Real.pi) • w) := by
    rw [Real.fourierInv_eq']
    congr 1 with w
    rw [smul_eq_mul, mul_comm]
    dsimp only [H]; congr 2; rw [inner_smul_left]
    simp only [conj_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  rw [hrew, Measure.integral_comp_smul volume H (2 * Real.pi), finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos htwo_pi_pos 3)), Complex.real_smul,
    inverseSpatialFourierTransform_def]
  congr 1; push_cast; ring

/-- **Three-dimensional spatial Fourier inversion theorem**: if `ρ` and its spatial Fourier
transform `spatialFourierTransform ρ` are integrable on `EuclideanSpace ℝ (Fin 3)` and `ρ` is
continuous at `x`, then `inverseSpatialFourierTransform (spatialFourierTransform ρ) x = ρ x`. -/
theorem inverseSpatialFourierTransform_spatialFourierTransform
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : Integrable ρ)
    (hF : Integrable (spatialFourierTransform ρ))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ContinuousAt ρ x) :
    inverseSpatialFourierTransform (spatialFourierTransform ρ) x = (ρ x : ℂ) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦ (ρ y : ℂ)
  have htwo_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg_fourier_eq : 𝓕 g = fun w ↦ spatialFourierTransform ρ ((2 * Real.pi) • w) :=
    funext (fourier_ofReal_eq_spatialFourierTransform_smul ρ)
  have hinv : 𝓕⁻ (𝓕 g) x = (ρ x : ℂ) :=
    hρ.ofReal.fourierInv_fourier_eq (by rw [hg_fourier_eq]; exact hF.comp_smul htwo_pi_pos.ne')
      (Complex.continuous_ofReal.continuousAt.comp hx)
  rw [hg_fourier_eq, fourierInv_comp_smul_two_pi] at hinv
  exact hinv

/-- Atomic electron density recovery from a real integrable X-ray form factor: if an integrable
density `ρ` has real spatial Fourier transform `fAtom` with `fAtom` integrable, then at every
continuity point `x` of `ρ`, `(ρ x : ℂ)` equals the inverse spatial Fourier transform of
`fAtom`. -/
theorem eq_inverseSpatialFourierTransform_of_formFactor
    {ρ fAtom : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : Integrable ρ) (hf_int : Integrable fAtom)
    (hf_eq : ∀ q, spatialFourierTransform ρ q = (fAtom q : ℂ))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ContinuousAt ρ x) :
    (ρ x : ℂ) = inverseSpatialFourierTransform (fun q ↦ (fAtom q : ℂ)) x := by
  have hF_fun : spatialFourierTransform ρ = fun q ↦ (fAtom q : ℂ) := funext hf_eq
  have hF_int : Integrable (spatialFourierTransform ρ) := by rw [hF_fun]; exact hf_int.ofReal
  rw [← hF_fun]
  exact (inverseSpatialFourierTransform_spatialFourierTransform hρ hF_int hx).symm

private lemma ofReal_re_inverseSpatialFourierTransform_of_hermitian
    {F : EuclideanSpace ℝ (Fin 3) → ℂ} (hF_symm : ∀ q, starRingEnd ℂ (F (-q)) = F q)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ((inverseSpatialFourierTransform F x).re : ℂ) = inverseSpatialFourierTransform F x := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [inverseSpatialFourierTransform_def, map_mul, ← integral_conj,
    show (1 / (2 * Real.pi) ^ 3 : ℂ) = ((1 / (2 * Real.pi) ^ 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.conj_ofReal]
  congr 1
  calc
    (∫ q : EuclideanSpace ℝ (Fin 3),
        starRingEnd ℂ (F q * Complex.exp (Complex.I * ↑(inner ℝ q x)))) =
        ∫ q : EuclideanSpace ℝ (Fin 3), F (-q) * Complex.exp (Complex.I * ↑(inner ℝ (-q) x)) := by
      congr 1 with q
      rw [map_mul, ← Complex.exp_conj, ← neg_neg q, hF_symm (-q), neg_neg]
      congr 2; simp [inner_neg_left]
    _ = ∫ q : EuclideanSpace ℝ (Fin 3), F q * Complex.exp (Complex.I * ↑(inner ℝ q x)) :=
      integral_neg_eq_self
        (fun q : EuclideanSpace ℝ (Fin 3) ↦ F q * Complex.exp (Complex.I * ↑(inner ℝ q x))) volume

/-- **Forward-inverse 3D Fourier inversion theorem**: if `F` is integrable and Hermitian-even
(`∀ q, starRingEnd ℂ (F (-q)) = F q`), `inverseSpatialFourierTransform F` is integrable, and `F`
is continuous at `q`, then
`spatialFourierTransform (fun r ↦ (inverseSpatialFourierTransform F r).re) q = F q`. -/
theorem spatialFourierTransform_inverseSpatialFourierTransform
    {F : EuclideanSpace ℝ (Fin 3) → ℂ} (hF : Integrable F)
    (hF_symm : ∀ q', starRingEnd ℂ (F (-q')) = F q')
    (hF_inv : Integrable (inverseSpatialFourierTransform F))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ContinuousAt F q) :
    spatialFourierTransform (fun r ↦ (inverseSpatialFourierTransform F r).re) q = F q := by
  let G : EuclideanSpace ℝ (Fin 3) → ℂ := fun w ↦ F ((2 * Real.pi) • w)
  have htwo_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hG_inv : ∀ r, 𝓕⁻ G r = inverseSpatialFourierTransform F r := fourierInv_comp_smul_two_pi F
  have hG_fourier_int : Integrable (𝓕 G) := by
    have hfun : 𝓕 G = fun r ↦ inverseSpatialFourierTransform F (-r) := by
      ext r; rw [← hG_inv (-r), Real.fourier_eq', Real.fourierInv_eq']
      congr 1 with w; simp only [inner_neg_right, smul_eq_mul]; ring_nf
    rw [hfun]; exact hF_inv.comp_neg
  let w₀ : EuclideanSpace ℝ (Fin 3) := (2 * Real.pi)⁻¹ • q
  have hw₀ : (2 * Real.pi) • w₀ = q := by
    dsimp only [w₀]; rw [smul_smul, mul_inv_cancel₀ htwo_pi_pos.ne', one_smul]
  have hG_cont : ContinuousAt G w₀ := by
    refine ContinuousAt.comp ?_ (continuous_const_smul (2 * Real.pi)).continuousAt
    rwa [hw₀]
  have hinv : 𝓕 (𝓕⁻ G) w₀ = G w₀ :=
    (hF.comp_smul htwo_pi_pos.ne').fourier_fourierInv_eq hG_fourier_int hG_cont
  have hre_eq :
      (fun r : EuclideanSpace ℝ (Fin 3) ↦
        ((inverseSpatialFourierTransform F r).re : ℂ)) = 𝓕⁻ G := by
    ext r; rw [ofReal_re_inverseSpatialFourierTransform_of_hermitian hF_symm r, hG_inv r]
  calc
    spatialFourierTransform (fun r ↦ (inverseSpatialFourierTransform F r).re) q =
        spatialFourierTransform (fun r ↦ (inverseSpatialFourierTransform F r).re)
          ((2 * Real.pi) • w₀) := by rw [hw₀]
    _ = 𝓕 (fun r : EuclideanSpace ℝ (Fin 3) ↦
          ((inverseSpatialFourierTransform F r).re : ℂ)) w₀ :=
      (fourier_ofReal_eq_spatialFourierTransform_smul
        (fun r ↦ (inverseSpatialFourierTransform F r).re) w₀).symm
    _ = 𝓕 (𝓕⁻ G) w₀ := by rw [hre_eq]
    _ = G w₀ := hinv
    _ = F q := by dsimp only [G]; rw [hw₀]

/-- Superposing identically zero atomic electron densities yields zero total electron density. -/
@[simp]
theorem totalElectronDensity_zero_fn {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    totalElectronDensity (fun _ _ ↦ (0 : ℝ)) r x = 0 := by
  simp [totalElectronDensity_def]

/-- If each atomic electron density `ρe i` is integrable on $\mathbb{R}^3$, then the superposed
sample electron density `totalElectronDensity ρe r` is integrable. -/
theorem integrable_totalElectronDensity {N : ℕ}
    {ρe : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hρ : ∀ i : Fin N, Integrable (ρe i)) :
    Integrable (totalElectronDensity ρe r) := by
  have hfun : totalElectronDensity ρe r = fun x ↦ ∑ i : Fin N, ρe i (x - r i) :=
    funext (totalElectronDensity_def ρe r)
  rw [hfun]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hρ i).comp_sub_right (r i)

private lemma integrable_fourier_integrand_of_integrable
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Integrable g) (q : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (g x : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x))) := by
  refine Integrable.mono hg (hg.ofReal.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with x
  have harg : -Complex.I * ↑(inner ℝ q x) = ↑(-inner ℝ q x) * Complex.I := by push_cast; ring
  rw [norm_mul, Complex.norm_real, harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Spatial Fourier transform of `totalElectronDensity`: if each atomic electron density `ρe i` is
integrable with spatial Fourier transform equal to the real atomic form factor `f i q` at `q`,
then the spatial Fourier transform of `totalElectronDensity ρe r` at `q` equals
`electronStructureAmplitude f r q` (`eq:pe_ri`). -/
theorem spatialFourierTransform_totalElectronDensity {N : ℕ}
    {ρe f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) {q : EuclideanSpace ℝ (Fin 3)}
    (hρ : ∀ i : Fin N, Integrable (ρe i))
    (hf : ∀ i : Fin N, spatialFourierTransform (ρe i) q = (f i q : ℂ)) :
    spatialFourierTransform (totalElectronDensity ρe r) q =
      electronStructureAmplitude f r q := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (ρe i (x - r i) : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x))) :=
    fun i _ ↦ integrable_fourier_integrand_of_integrable ((hρ i).comp_sub_right (r i)) q
  have hsum : spatialFourierTransform (totalElectronDensity ρe r) q =
      ∑ i : Fin N, ∫ x : EuclideanSpace ℝ (Fin 3),
        (ρe i (x - r i) : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x)) := by
    rw [spatialFourierTransform_def, ← integral_finsetSum Finset.univ hint]
    congr 1 with x
    rw [totalElectronDensity_def, Complex.ofReal_sum, Finset.sum_mul]
  rw [hsum, electronStructureAmplitude_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hshift :
      (∫ x : EuclideanSpace ℝ (Fin 3),
          (ρe i (x - r i) : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x))) =
        ∫ y : EuclideanSpace ℝ (Fin 3),
          ((ρe i y : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q y))) *
            Complex.exp (-Complex.I * ↑(inner ℝ q (r i))) := by
    have hsub :
        (∫ x : EuclideanSpace ℝ (Fin 3),
            (ρe i (x - r i) : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x))) =
          ∫ y : EuclideanSpace ℝ (Fin 3),
            (ρe i y : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (y + r i))) := by
      simpa [sub_add_cancel] using
        integral_sub_right_eq_self
          (fun y : EuclideanSpace ℝ (Fin 3) ↦
            (ρe i y : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (y + r i)))) (r i)
    rw [hsub]
    congr 1 with y
    rw [mul_assoc, ← Complex.exp_add, inner_add_right, Complex.ofReal_add]; congr 2; ring
  rw [hshift, integral_mul_const, ← spatialFourierTransform_def, hf i]

/-- Derivation of Eq. (`eq:pe_ri`) directly from the inverse-Fourier atomic electron density
definition $\rho^{\mathrm{e}}_i(\bm{r}) = \frac{1}{(2\pi)^3}\int f_i(\bm{q})\,
\mathrm{e}^{\mathrm{i}\bm{q}\cdot\bm{r}}\,\mathrm{d}^3\bm{q}$: for integrable, inversion-symmetric
form factors `f i` continuous at `q` whose inverse spatial Fourier transforms are integrable,
the spatial Fourier transform of the superposed total electron density equals
`electronStructureAmplitude f r q`. -/
theorem spatialFourierTransform_totalElectronDensity_of_inverseFourier {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) {q : EuclideanSpace ℝ (Fin 3)}
    (hf_int : ∀ i : Fin N, Integrable (f i))
    (hf_even : ∀ i : Fin N, ∀ q', f i (-q') = f i q')
    (hinv_int : ∀ i : Fin N,
      Integrable (inverseSpatialFourierTransform (fun q' ↦ (f i q' : ℂ))))
    (hq : ∀ i : Fin N, ContinuousAt (f i) q) :
    spatialFourierTransform
        (totalElectronDensity
          (fun i x ↦ (inverseSpatialFourierTransform (fun q' ↦ (f i q' : ℂ)) x).re) r) q =
      electronStructureAmplitude f r q := by
  refine spatialFourierTransform_totalElectronDensity r
    (fun i ↦ Complex.reCLM.integrable_comp (hinv_int i)) fun i ↦ ?_
  exact spatialFourierTransform_inverseSpatialFourierTransform
    (hf_int i).ofReal (fun q' ↦ by simp [hf_even i q']) (hinv_int i)
    (Complex.continuous_ofReal.continuousAt.comp (hq i))

end Papers.arxiv_2204_13241

module
/- Source paper attribution (adapted work):
   Adapted from A. Chertock et al. (https://arxiv.org/abs/2202.00327v1); copyright (c) 2022 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md. -/
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.OddMoments
/-!
# Maxwellian Velocity Moments and Chapman–Enskog Stress Expansion (`arXiv:2202.00327`)

Complete, `sorry`-free, standard Lean axioms Lean 4 formalization of the kinetic Maxwellian
distribution, its identification with isotropic multivariate Gaussian laws, the leading-order Cauchy
stress tensor, dominated parametric differentiation under the velocity integral, and the first-order
Chapman–Enskog stress tensor expansion from *On a hybrid continuum-kinetic model for complex fluids*
(`Hybrid_complex_fluids_submitted.tex`, Section 2, lines 319–520).

All declarations are stated in general spatial dimension `d : ℕ` on `EuclideanSpace ℝ (Fin d)` in
namespace `Papers.arxiv_2202_00327`, with non-vacuity and sharpness witnesses evaluated in `d = 2`.

## Main declarations

- **Maxwellian & Gaussian bridge**: `maxwellian`, `isotropicCovariance_posDef`,
  `maxwellian_eq_mul_multivariateGaussianPDFReal`, `integral_mul_maxwellian`,
  `integrable_mul_maxwellian`, `integrable_mul_maxwellian_iff`, `integral_maxwellian`,
  `integral_coord_mul_maxwellian`, `integrable_one_add_norm_pow_mul_maxwellian`,
  `integrable_poly_mul_maxwellian`.
- **Leading-order stress**: `leadingStressTensor`, `leadingStressTensor_eq`,
  `leadingStressTensor_matrix_eq`.
- **Chain rule & dominated differentiation**: `hasDerivAt_maxwellian_density`,
  `hasDerivAt_maxwellian_density_div`, `hasFDerivAt_maxwellian_vel`,
  `fderiv_maxwellian_vel_apply`, `fderiv_maxwellian_vel_single`, `hasFDerivAt_maxwellian_param`,
  `hasFDerivAt_maxwellian_comp`, `fderiv_maxwellian_comp_apply`, `hasDerivAt_maxwellian_comp`,
  `maxwellian_partialDeriv_chain`, `sum_coord_mul_partialDeriv_maxwellian_eq`,
  `hasDerivAt_integral_mul_maxwellian`, `hasDerivAt_integral_poly_mul_maxwellian`,
  `hasFDerivAt_integral_mul_maxwellian`, `hasFDerivAt_integral_poly_mul_maxwellian`,
  `fderiv_integral_poly_mul_maxwellian_apply`.
- **Chapman–Enskog stress**: `cePartA1`, `cePartA2`, `ceMomentTildeA1`–`ceMomentTildeA4`,
  `ceMomentTildeA2_eq_simplified`, `hasDerivAt_integral_centeredSq_mul_maxwellian_eq_tildeA3`,
  `sum_fderiv_integral_centeredSq_mul_vel_maxwellian_eq_tildeA1_add_tildeA2`,
  `firstOrderStressTensor`, `firstOrderStressTensorMicro`, `firstOrderStressTensorMacro`.
- **Witnesses (`d = 2`)**: `witness_leadingStressTensor_dim2`,
  `witness_firstOrderStressTensor_dim2`, `witness_dominated_diff_dim2`.

## Source correspondence

Coverage of `Hybrid_complex_fluids_submitted.tex`, Section 2:
- `lines 319–325` (`\eqref{max}`): `maxwellian`, `integral_maxwellian`,
  `integral_coord_mul_maxwellian`.
- `lines 406–417` (`\eqref{T0}`, `\eqref{T0a}`): `leadingStressTensor`,
  `leadingStressTensor_eq`, `leadingStressTensor_matrix_eq`.
- `lines 428–442` (`\eqref{chain}`, `\eqref{T12}`): `maxwellian_partialDeriv_chain`,
  `sum_coord_mul_partialDeriv_maxwellian_eq`, `cePartA1`, `cePartA2`, and dominated parametric
  differentiation (`hasDerivAt_integral_mul_maxwellian`, `hasFDerivAt_integral_mul_maxwellian`).
- `lines 451–498` (`\tilde A₁`–`\tilde A₄`, `\label{time_f0}`, `\label{T12y}`):
  `ceMomentTildeA1`–`ceMomentTildeA4`, `ceMomentTildeA1_eq`–`ceMomentTildeA4_eq`,
  `hasDerivAt_integral_centeredSq_mul_maxwellian_eq_tildeA3`,
  `sum_fderiv_integral_centeredSq_mul_vel_maxwellian_eq_tildeA1_add_tildeA2`.
- `lines 421–425`, `499–520` (`\eqref{T1}`, `\eqref{T1a}`, `\eqref{T1b}`):
  `firstOrderStressTensor`, `firstOrderStressTensor_eq`, `firstOrderStressTensorMicro`,
  `firstOrderStressTensorMacro`, `firstOrderStressTensor_matrix_eq`.

## Formalization notes

None for the stated identities (we note that in the intermediate expansion of `\tilde A₂` on
line 460 of `Hybrid_complex_fluids_submitted.tex`, the vanishing odd-moment coefficient is
printed as `\tilde u_m` rather than `\tilde u_ℓ`; our formalization expands `v_ℓ = (v_ℓ - u_ℓ) +
u_ℓ` faithfully, and explicitly guards the `ρ ≠ 0` hypothesis implicit in `\eqref{T12}`,
`\eqref{T1a}`, and `\eqref{T1b}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2202_00327

/-! ### 1. Maxwellian distribution and Gaussian measure bridge -/

section Maxwellian

/-- The `d`-dimensional Maxwellian distribution `M_{(ρ, u)}(v)` with gas constant `R`,
temperature `T`, density `ρ`, and mean velocity `u` (`\eqref{max}`, lines 322–325). -/
def maxwellian (d : ℕ) (R T ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ρ / (2 * Real.pi * R * T) ^ ((d : ℝ) / 2)) * Real.exp (-‖v - u‖ ^ 2 / (2 * R * T))

/-- Unfolding lemma for `maxwellian`. -/
theorem maxwellian_def (d : ℕ) (R T ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    maxwellian d R T ρ u v =
      (ρ / (2 * Real.pi * R * T) ^ ((d : ℝ) / 2)) * Real.exp (-‖v - u‖ ^ 2 / (2 * R * T)) :=
  rfl

/-- At zero density `ρ = 0`, the Maxwellian vanishes identically. -/
@[simp, grind =]
theorem maxwellian_zero_density (d : ℕ) (R T : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    maxwellian d R T 0 u v = 0 := by simp [maxwellian_def]

/-- Factorization `M_{(ρ, u)}(v) = ρ * M_{(1, u)}(v)`. -/
theorem maxwellian_eq_mul_one (d : ℕ) (R T ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    maxwellian d R T ρ u v = ρ * maxwellian d R T 1 u v := by
  simp only [maxwellian_def]; ring

/-- The Maxwellian is strictly positive whenever `0 < R`, `0 < T`, and `0 < ρ`. -/
theorem maxwellian_pos {d : ℕ} {R T ρ : ℝ} (hR : 0 < R) (hT : 0 < T) (hρ : 0 < ρ)
    (u v : EuclideanSpace ℝ (Fin d)) : 0 < maxwellian d R T ρ u v := by
  rw [maxwellian_def]; positivity

/-- The Maxwellian is nonnegative whenever `0 ≤ R`, `0 ≤ T`, and `0 ≤ ρ`. -/
theorem maxwellian_nonneg {d : ℕ} {R T ρ : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (hρ : 0 ≤ ρ)
    (u v : EuclideanSpace ℝ (Fin d)) : 0 ≤ maxwellian d R T ρ u v := by
  rw [maxwellian_def]
  have hbase : 0 ≤ 2 * Real.pi * R * T := by positivity
  exact mul_nonneg (div_nonneg hρ (Real.rpow_nonneg hbase _)) (Real.exp_nonneg _)

/-- Continuity of the Maxwellian in velocity `v`. -/
@[fun_prop]
theorem continuous_maxwellian (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Continuous (maxwellian d R T ρ u) := by
  unfold maxwellian; fun_prop

/-- Measurability of the Maxwellian in velocity `v`. -/
@[fun_prop]
theorem measurable_maxwellian (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (maxwellian d R T ρ u) :=
  (continuous_maxwellian d R T ρ u).measurable

/-- The isotropic covariance matrix `(R * T) • 1` is positive definite for `0 < R` and
`0 < T` in every dimension `d : ℕ`. -/
theorem isotropicCovariance_posDef {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (mul_pos hR hT)

private theorem isoCov_inv {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (R * T)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (mul_pos hR hT).ne',
    one_smul, mul_one]

private theorem isoCov_toEuclideanLin {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    (((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin x) = (R * T)⁻¹ • x := by
  rw [isoCov_inv hR hT]; ext i; simp

/-- Exact identification of `maxwellian d R T ρ u v` with `ρ` times the multivariate Gaussian
density of mean `u` and isotropic covariance `(R * T) • 1`. -/
theorem maxwellian_eq_mul_multivariateGaussianPDFReal {d : ℕ} {R T : ℝ} (hR : 0 < R)
    (hT : 0 < T) (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    maxwellian d R T ρ u v =
      ρ * TauCeti.Probability.multivariateGaussianPDFReal u
        ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) v := by
  have hRT : 0 < R * T := mul_pos hR hT
  have hπ : 0 < 2 * Real.pi := by positivity
  have hdet : ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = (R * T) ^ d := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hdet_rpow : ((R * T) ^ d : ℝ) ^ (-(1 : ℝ) / 2) = (R * T) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast (R * T) d, ← Real.rpow_mul hRT.le]; congr 1; ring
  have hnorm_fac : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (R * T) ^ (-(d : ℝ) / 2) =
      ((2 * Real.pi * R * T) ^ ((d : ℝ) / 2))⁻¹ := by
    rw [← Real.mul_rpow hπ.le hRT.le, ← mul_assoc, neg_div, Real.rpow_neg (by positivity)]
  have hquad : -⟪v - u, ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin (v - u)⟫_ℝ / 2 =
      -‖v - u‖ ^ 2 / (2 * R * T) := by
    rw [isoCov_toEuclideanLin hR hT, inner_smul_right, real_inner_self_eq_norm_sq]
    have hRT_ne : R * T ≠ 0 := hRT.ne'
    field_simp [hRT_ne]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [maxwellian_def, Fintype.card_fin, hdet, hdet_rpow, hquad, ← mul_assoc, ← mul_assoc,
    mul_assoc ρ, hnorm_fac, div_eq_mul_inv]

private lemma isoGaussian_withDensity_facts {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin d)) :
    let S : Matrix (Fin d) (Fin d) ℝ := (R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)
    ProbabilityTheory.multivariateGaussian u S =
        volume.withDensity (TauCeti.Probability.multivariateGaussianPDF u S) ∧
      Measurable (TauCeti.Probability.multivariateGaussianPDF u S) ∧
      ∀ᵐ v ∂volume, TauCeti.Probability.multivariateGaussianPDF u S v < ⊤ :=
  ⟨TauCeti.Probability.multivariateGaussian_eq_withDensity (isotropicCovariance_posDef hR hT) u,
    TauCeti.Probability.measurable_multivariateGaussianPDF u _,
    ae_of_all _ fun v ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top u _ v⟩

/-- Bridge between Lebesgue velocity integrals against `maxwellian d R T ρ u` and expectations
under the isotropic multivariate Gaussian law `N(u, (R * T) • 1)`. -/
theorem integral_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin d), Φ v * maxwellian d R T ρ u v) =
      ρ * ∫ v, Φ v ∂ProbabilityTheory.multivariateGaussian u
        ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨hwd, hmeas, hlt⟩ := isoGaussian_withDensity_facts hR hT u
  rw [hwd, integral_withDensity_eq_integral_toReal_smul hmeas hlt, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
  rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
    maxwellian_eq_mul_multivariateGaussianPDFReal hR hT]
  ring

/-- Transfer of integrability from the isotropic Gaussian law `N(u, (R * T) • 1)` to Lebesgue
integration against `maxwellian d R T ρ u`. -/
theorem integrable_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : Integrable Φ (ProbabilityTheory.multivariateGaussian u
      ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)))) :
    Integrable (fun v ↦ Φ v * maxwellian d R T ρ u v) := by
  obtain ⟨hwd, hmeas, hlt⟩ := isoGaussian_withDensity_facts hR hT u
  rw [hwd, integrable_withDensity_iff_integrable_smul' hmeas hlt] at hΦ
  have heq : (fun v ↦ Φ v * maxwellian d R T ρ u v) =
      fun v ↦ ρ * ((TauCeti.Probability.multivariateGaussianPDF u
        ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) v).toReal • Φ v) := by
    funext v; rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
      maxwellian_eq_mul_multivariateGaussianPDFReal hR hT]; ring
  exact heq ▸ hΦ.const_mul ρ

/-- Characterization of Lebesgue integrability against `maxwellian d R T ρ u` when `ρ ≠ 0`. -/
theorem integrable_mul_maxwellian_iff {d : ℕ} {R T ρ : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hρ : ρ ≠ 0) (u : EuclideanSpace ℝ (Fin d)) {Φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    Integrable (fun v ↦ Φ v * maxwellian d R T ρ u v) ↔
      Integrable Φ (ProbabilityTheory.multivariateGaussian u
        ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  refine ⟨fun h ↦ ?_, integrable_mul_maxwellian hR hT ρ u⟩
  obtain ⟨hwd, hmeas, hlt⟩ := isoGaussian_withDensity_facts hR hT u
  rw [hwd, integrable_withDensity_iff_integrable_smul' hmeas hlt]
  have heq : (fun v ↦ (TauCeti.Probability.multivariateGaussianPDF u
        ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) v).toReal • Φ v) =
      fun v ↦ ρ⁻¹ * (Φ v * maxwellian d R T ρ u v) := by
    funext v; rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
      maxwellian_eq_mul_multivariateGaussianPDFReal hR hT]; field_simp [hρ]
  exact heq ▸ h.const_mul ρ⁻¹

/-- Mass conservation: the velocity integral of `maxwellian d R T ρ u` equals `ρ`. -/
theorem integral_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∫ v : EuclideanSpace ℝ (Fin d), maxwellian d R T ρ u v) = ρ := by
  have h := integral_mul_maxwellian hR hT ρ u (fun _ ↦ (1 : ℝ))
  simp only [one_mul, integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  exact h

/-- Momentum conservation: the `i`-th velocity moment of `maxwellian d R T ρ u` equals
`ρ * u i`. -/
theorem integral_coord_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), v i * maxwellian d R T ρ u v) = ρ * u i := by
  rw [integral_mul_maxwellian hR hT ρ u (fun v ↦ v i),
    TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Polynomial norm weights `(1 + ‖v‖) ^ k` are integrable against `maxwellian d R T ρ u`. -/
theorem integrable_one_add_norm_pow_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖) ^ k * maxwellian d R T ρ u v) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.multivariateGaussian u ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ))
  refine integrable_mul_maxwellian hR hT ρ u ?_
  have hid : MemLp (fun v : EuclideanSpace ℝ (Fin d) ↦ v) k μ :=
    ProbabilityTheory.IsGaussian.memLp_id μ k (by simp)
  have hsum : MemLp (fun v : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖v‖) k μ :=
    (memLp_const (1 : ℝ)).add hid.norm
  refine hsum.integrable_norm_pow'.congr (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (by positivity)]

/-- Any measurable velocity observable with polynomial growth `|Φ v| ≤ C * (1 + ‖v‖) ^ k` is
integrable against `maxwellian d R T ρ u`. -/
theorem integrable_poly_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_poly : ∃ C : ℝ, ∃ k : ℕ, ∀ v, |Φ v| ≤ C * (1 + ‖v‖) ^ k) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ Φ v * maxwellian d R T ρ u v) := by
  obtain ⟨C, k, hCk⟩ := hΦ_poly
  have hdom : Integrable (fun v ↦ C * ((1 + ‖v‖) ^ k * maxwellian d R T |ρ| u v)) :=
    (integrable_one_add_norm_pow_mul_maxwellian hR hT |ρ| u k).const_mul C
  refine hdom.mono' (hΦ_meas.mul (continuous_maxwellian d R T ρ u).aestronglyMeasurable)
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, maxwellian_eq_mul_one d R T ρ u v, abs_mul,
    abs_of_pos (maxwellian_pos hR hT zero_lt_one u v), ← maxwellian_eq_mul_one]
  calc |Φ v| * maxwellian d R T |ρ| u v
      ≤ (C * (1 + ‖v‖) ^ k) * maxwellian d R T |ρ| u v :=
        mul_le_mul_of_nonneg_right (hCk v)
          (maxwellian_nonneg hR.le hT.le (abs_nonneg ρ) u v)
    _ = C * ((1 + ‖v‖) ^ k * maxwellian d R T |ρ| u v) := by ring

end Maxwellian

/-! ### 2. Leading-order stress tensor `(T0)` and `(T0a)` -/

section LeadingStressTensor

/-- Leading-order Cauchy stress tensor entry `\mathcal{T}^{(0)}_{ij}` (`\eqref{T0}`,
lines 406–410). -/
def leadingStressTensor (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d), (v j - u j) * (v i - u i) * maxwellian d R T ρ u v

/-- Unfolding lemma for `leadingStressTensor`. -/
theorem leadingStressTensor_def (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    leadingStressTensor d R T ρ u i j =
      ∫ v : EuclideanSpace ℝ (Fin d), (v j - u j) * (v i - u i) * maxwellian d R T ρ u v :=
  rfl

/-- At zero density `ρ = 0`, the leading-order stress tensor vanishes identically. -/
@[simp, grind =]
theorem leadingStressTensor_zero_density (d : ℕ) (R T : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : leadingStressTensor d R T 0 u i j = 0 := by simp [leadingStressTensor_def]

/-- Exact evaluation `\mathcal{T}^{(0)}_{ij} = \tilde{p} \delta_{ij} = \tilde{\rho} R T \delta_{ij}`
(`\eqref{T0}`, line 409) in every dimension `d : ℕ`. -/
theorem leadingStressTensor_eq {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    leadingStressTensor d R T ρ u i j = (ρ * R * T) * (if i = j then 1 else 0) := by
  let S : Matrix (Fin d) (Fin d) ℝ := (R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS : S.PosSemidef := (isotropicCovariance_posDef hR hT).posSemidef
  have hmean : ∀ k : Fin d, (ProbabilityTheory.multivariateGaussian u S)[fun v ↦ v k] = u k :=
    fun k ↦ TauCeti.Probability.integral_eval_multivariateGaussian u S k
  have hcov : cov[fun v ↦ v j, fun v ↦ v i; ProbabilityTheory.multivariateGaussian u S] =
      S j i :=
    ProbabilityTheory.covariance_eval_multivariateGaussian hS j i
  rw [ProbabilityTheory.covariance, hmean, hmean,
    (by simp [S, Matrix.one_apply, eq_comm] : S j i = (R * T) * (if i = j then 1 else 0))] at hcov
  rw [leadingStressTensor_def,
    integral_mul_maxwellian hR hT ρ u (fun v ↦ (v j - u j) * (v i - u i)), hcov]
  ring

/-- Matrix form `\mathcal{T}^{(0)} = \tilde{p} \mathbb{I}` (`\eqref{T0a}`, line 415) with
`\tilde{p} = \tilde{\rho} R T`. -/
theorem leadingStressTensor_matrix_eq {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    Matrix.of (leadingStressTensor d R T ρ u) =
      (ρ * R * T) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j; simp [Matrix.of_apply, leadingStressTensor_eq hR hT, Matrix.one_apply]

end LeadingStressTensor

/-! ### 3. Pointwise chain rule and dominated differentiation under `∫_v` -/

section Derivatives

/-- Density derivative of the Maxwellian: `∂_ρ M_{(ρ, u)}(v) = M_{(1, u)}(v)`. -/
theorem hasDerivAt_maxwellian_density (d : ℕ) (R T ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ maxwellian d R T r u v) (maxwellian d R T 1 u v) ρ := by
  have heq : (fun r ↦ maxwellian d R T r u v) = fun r ↦ r * maxwellian d R T 1 u v :=
    funext fun r ↦ maxwellian_eq_mul_one d R T r u v
  rw [heq]; simpa using (hasDerivAt_id ρ).mul_const (maxwellian d R T 1 u v)

/-- Density derivative in ratio form: `∂_ρ M_{(ρ, u)}(v) = M_{(ρ, u)}(v) / ρ` for `ρ ≠ 0`. -/
theorem hasDerivAt_maxwellian_density_div {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (R T : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ maxwellian d R T r u v) (maxwellian d R T ρ u v / ρ) ρ := by
  have heq : maxwellian d R T 1 u v = maxwellian d R T ρ u v / ρ := by
    rw [maxwellian_eq_mul_one d R T ρ u v]; field_simp [hρ]
  simpa only [heq] using hasDerivAt_maxwellian_density d R T ρ u v

/-- Fréchet derivative of the Maxwellian with respect to the bulk velocity `u`. -/
theorem hasFDerivAt_maxwellian_vel {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w ↦ maxwellian d R T ρ w v)
      ((maxwellian d R T ρ u v / (R * T)) • innerSL ℝ (v - u)) u := by
  have hnorm : HasFDerivAt (fun w ↦ ‖w - v‖ ^ 2) (2 • innerSL ℝ (u - v)) u :=
    TauCeti.hasFDerivAt_norm_sq_sub v u
  have hexp_arg : HasFDerivAt (fun w ↦ -‖v - w‖ ^ 2 / (2 * R * T))
      ((1 / (R * T)) • innerSL ℝ (v - u)) u := by
    have hmul := hnorm.const_mul (-(2 * R * T)⁻¹)
    have hfun : (fun w ↦ -‖v - w‖ ^ 2 / (2 * R * T)) =
        fun w ↦ (-(2 * R * T)⁻¹) * ‖w - v‖ ^ 2 := by
      funext w; rw [norm_sub_rev v w]; ring
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext w
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, one_div]
    rw [← neg_sub v u, inner_neg_left]; field_simp [hR, hT, h2]
  refine ((hexp_arg.exp).const_mul (ρ / (2 * Real.pi * R * T) ^ ((d : ℝ) / 2))).congr_fderiv ?_
  ext w
  simp only [maxwellian_def, smul_apply, innerSL_apply_apply, smul_eq_mul, one_div]; ring

/-- Directional evaluation of the velocity Fréchet derivative of `maxwellian`. -/
theorem fderiv_maxwellian_vel_apply {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (ρ : ℝ)
    (u v δu : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w ↦ maxwellian d R T ρ w v) u δu =
      (⟪v - u, δu⟫_ℝ / (R * T)) * maxwellian d R T ρ u v := by
  rw [(hasFDerivAt_maxwellian_vel hR hT ρ u v).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

/-- Coordinate partial derivative `∂_{u_m} M_{(ρ, u)}(v) = ((v_m - u_m) / (R * T)) M_{(ρ, u)}(v)`
(lines 436–439). -/
theorem fderiv_maxwellian_vel_single {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    fderiv ℝ (fun w ↦ maxwellian d R T ρ w v) u (EuclideanSpace.single m 1) =
      ((v m - u m) / (R * T)) * maxwellian d R T ρ u v := by
  rw [fderiv_maxwellian_vel_apply hR hT ρ u v (EuclideanSpace.single m 1),
    EuclideanSpace.inner_single_right]
  simp

/-- Joint Fréchet derivative of `(ρ, u) ↦ maxwellian d R T ρ u v`. -/
theorem hasFDerivAt_maxwellian_param {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ maxwellian d R T p.1 p.2 v)
      ((maxwellian d R T 1 u v) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        ((maxwellian d R T ρ u v / (R * T)) • innerSL ℝ (v - u)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) (ρ, u) := by
  have h1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) (ρ, u) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2)
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) (ρ, u) :=
    hasFDerivAt_snd
  have h2 := (hasFDerivAt_maxwellian_vel hR hT 1 u v).comp (ρ, u) hsnd
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ maxwellian d R T p.1 p.2 v) =
      fun p ↦ p.1 * maxwellian d R T 1 p.2 v := funext fun p ↦ maxwellian_eq_mul_one d R T p.1 p.2 v
  rw [hfun]
  refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  rcases p with ⟨δρ, δu⟩
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
  rw [maxwellian_eq_mul_one d R T ρ u v]; ring

/-- Pointwise Fréchet chain rule for a Maxwellian along general differentiable trajectories
`ρ_fn, u_fn` on a normed space `X`. -/
theorem hasFDerivAt_maxwellian_comp {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ρ_fn : X → ℝ} {u_fn : X → EuclideanSpace ℝ (Fin d)} {x₀ : X}
    {dρ : X →L[ℝ] ℝ} {du : X →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hρ : HasFDerivAt ρ_fn dρ x₀) (hu : HasFDerivAt u_fn du x₀)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ maxwellian d R T (ρ_fn x) (u_fn x) v)
      ((maxwellian d R T 1 (u_fn x₀) v) • dρ +
        ((maxwellian d R T (ρ_fn x₀) (u_fn x₀) v / (R * T)) •
          innerSL ℝ (v - u_fn x₀)).comp du) x₀ := by
  refine ((hasFDerivAt_maxwellian_param hR hT (ρ_fn x₀) (u_fn x₀) v).comp x₀
    (hρ.prodMk hu)).congr_fderiv ?_
  ext δx
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]

/-- Directional evaluation of the Fréchet chain rule when `ρ_fn x₀ ≠ 0`. -/
theorem fderiv_maxwellian_comp_apply {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ρ_fn : X → ℝ} {u_fn : X → EuclideanSpace ℝ (Fin d)} {x₀ : X}
    (hρ : DifferentiableAt ℝ ρ_fn x₀) (hu : DifferentiableAt ℝ u_fn x₀)
    (hρ0 : ρ_fn x₀ ≠ 0) (v : EuclideanSpace ℝ (Fin d)) (δx : X) :
    fderiv ℝ (fun x ↦ maxwellian d R T (ρ_fn x) (u_fn x) v) x₀ δx =
      (fderiv ℝ ρ_fn x₀ δx / ρ_fn x₀ + ⟪v - u_fn x₀, fderiv ℝ u_fn x₀ δx⟫_ℝ / (R * T)) *
        maxwellian d R T (ρ_fn x₀) (u_fn x₀) v := by
  rw [(hasFDerivAt_maxwellian_comp hR hT hρ.hasFDerivAt hu.hasFDerivAt v).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [maxwellian_eq_mul_one d R T (ρ_fn x₀) (u_fn x₀) v]
  field_simp [hρ0]

/-- Time-derivative chain rule (`\label{time_f0}`, lines 469–470):
`∂_t M = (M / ρ) ∂_t ρ + ∑_m ((v_m - u_m) / (RT)) M ∂_t u_m`. -/
theorem hasDerivAt_maxwellian_comp {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    {ρ_fn : ℝ → ℝ} {u_fn : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ ρ' : ℝ}
    {u' : EuclideanSpace ℝ (Fin d)}
    (hρ : HasDerivAt ρ_fn ρ' t₀) (hu : HasDerivAt u_fn u' t₀)
    (hρ0 : ρ_fn t₀ ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ maxwellian d R T (ρ_fn t) (u_fn t) v)
      ((maxwellian d R T (ρ_fn t₀) (u_fn t₀) v / ρ_fn t₀) * ρ' +
        ∑ m : Fin d, ((v m - u_fn t₀ m) / (R * T)) *
          maxwellian d R T (ρ_fn t₀) (u_fn t₀) v * u' m) t₀ := by
  refine (hasFDerivAt_maxwellian_comp hR hT hρ.hasFDerivAt hu.hasFDerivAt v).hasDerivAt.congr_deriv
    ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  rw [maxwellian_eq_mul_one d R T (ρ_fn t₀) (u_fn t₀) v]
  have hsum : ∑ i : Fin d, u' i * (v i - u_fn t₀ i) = ∑ i : Fin d, (v i - u_fn t₀ i) * u' i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hfactor : ∑ m : Fin d, ((v m - u_fn t₀ m) / (R * T)) *
      (ρ_fn t₀ * maxwellian d R T 1 (u_fn t₀) v) * u' m =
      ((ρ_fn t₀ * maxwellian d R T 1 (u_fn t₀) v) / (R * T)) *
        ∑ m : Fin d, (v m - u_fn t₀ m) * u' m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum, hfactor]; field_simp [hρ0, hR, hT]

/-- Pointwise coordinate chain rule (`\eqref{chain}`, lines 429–430):
`∂_{y_l} M = ∂_ρ M · ∂_{y_l} ρ + ∑_m ∂_{u_m} M · ∂_{y_l} u_m`. -/
theorem maxwellian_partialDeriv_chain {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    {ρ_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {u_fn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y₀ : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ ρ_fn y₀) (hu : DifferentiableAt ℝ u_fn y₀)
    (v : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    fderiv ℝ (fun y ↦ maxwellian d R T (ρ_fn y) (u_fn y) v) y₀ (EuclideanSpace.single l 1) =
      deriv (fun r ↦ maxwellian d R T r (u_fn y₀) v) (ρ_fn y₀) *
          fderiv ℝ ρ_fn y₀ (EuclideanSpace.single l 1) +
        ∑ m : Fin d,
          fderiv ℝ (fun w ↦ maxwellian d R T (ρ_fn y₀) w v) (u_fn y₀)
            (EuclideanSpace.single m 1) *
            (fderiv ℝ u_fn y₀ (EuclideanSpace.single l 1) m) := by
  rw [(hasFDerivAt_maxwellian_comp hR hT hρ.hasFDerivAt hu.hasFDerivAt v).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, (hasDerivAt_maxwellian_density d R T (ρ_fn y₀) (u_fn y₀) v).deriv]
  have hvel : ∀ m : Fin d,
      fderiv ℝ (fun w ↦ maxwellian d R T (ρ_fn y₀) w v) (u_fn y₀) (EuclideanSpace.single m 1) =
        ((v m - u_fn y₀ m) / (R * T)) * maxwellian d R T (ρ_fn y₀) (u_fn y₀) v :=
    fun m ↦ fderiv_maxwellian_vel_single hR hT (ρ_fn y₀) (u_fn y₀) v m
  simp_rw [hvel, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_; ring

private theorem maxwellian_envelope_bound {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {u₀ u : EuclideanSpace ℝ (Fin d)} (hu : ‖u - u₀‖ ≤ 1) (v : EuclideanSpace ℝ (Fin d)) :
    maxwellian d R T 1 u v ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * R * T)) * maxwellian d R (2 * T) 1 u₀ v := by
  have hRT : 0 < 2 * R * T := by positivity
  have htri : ‖v - u₀‖ ≤ ‖v - u‖ + 1 := by
    calc ‖v - u₀‖ = ‖(v - u) + (u - u₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v - u‖ + ‖u - u₀‖ := norm_add_le _ _
      _ ≤ ‖v - u‖ + 1 := add_le_add_right hu _
  have hsq : ‖v - u₀‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖v - u‖ - 1)]
  have hexp_arg : -‖v - u‖ ^ 2 / (2 * R * T) ≤
      1 / (2 * R * T) + -‖v - u₀‖ ^ 2 / (2 * R * (2 * T)) := by
    rw [div_add_div _ _ hRT.ne' (by positivity)]
    have hnum : (-‖v - u‖ ^ 2) * (2 * R * (2 * T)) ≤
        1 * (2 * R * (2 * T)) + (2 * R * T) * (-‖v - u₀‖ ^ 2) := by nlinarith [mul_pos hR hT]
    calc -‖v - u‖ ^ 2 / (2 * R * T)
        = ((-‖v - u‖ ^ 2) * (2 * R * (2 * T))) / ((2 * R * T) * (2 * R * (2 * T))) := by
          field_simp [hR.ne', hT.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  have hpow2 : (2 * Real.pi * R * (2 * T)) ^ ((d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi * R * T) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hpi : (0 : ℝ) < (2 * Real.pi * R * T) ^ ((d : ℝ) / 2) := by positivity
  rw [maxwellian_def, maxwellian_def, hpow2]
  calc (1 / (2 * Real.pi * R * T) ^ ((d : ℝ) / 2)) * Real.exp (-‖v - u‖ ^ 2 / (2 * R * T))
      ≤ (1 / (2 * Real.pi * R * T) ^ ((d : ℝ) / 2)) *
          Real.exp (1 / (2 * R * T) + -‖v - u₀‖ ^ 2 / (2 * R * (2 * T))) := by gcongr
    _ = _ := by rw [Real.exp_add]; field_simp [h2pos.ne', hpi.ne']

private theorem integrable_base_of_dom {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_dom : Integrable (fun v ↦ |Φ v| * (1 + ‖v - u‖) * maxwellian d R (2 * T) 1 u v)) :
    Integrable (fun v ↦ Φ v * maxwellian d R T ρ u v) := by
  let C : ℝ := |ρ| * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * R * T)))
  refine (hΦ_dom.const_mul C).mono'
    (hΦ_meas.mul (continuous_maxwellian d R T ρ u).aestronglyMeasurable) (ae_of_all _ fun v ↦ ?_)
  have hM := maxwellian_envelope_bound hR hT (by simp : ‖u - u‖ ≤ 1) v
  have h1 : (1 : ℝ) ≤ 1 + ‖v - u‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hM2_nn : 0 ≤ maxwellian d R (2 * T) 1 u v :=
    maxwellian_nonneg hR.le (by positivity) zero_le_one u v
  rw [Real.norm_eq_abs, abs_mul, maxwellian_eq_mul_one d R T ρ u v, abs_mul,
    abs_of_pos (maxwellian_pos hR hT zero_lt_one u v)]
  calc |Φ v| * (|ρ| * maxwellian d R T 1 u v)
      ≤ |Φ v| * (|ρ| * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * R * T)) *
          maxwellian d R (2 * T) 1 u v)) := by gcongr
    _ ≤ (|Φ v| * (1 + ‖v - u‖)) * (|ρ| * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * R * T)) *
          maxwellian d R (2 * T) 1 u v)) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) h1) (by positivity)
    _ = C * (|Φ v| * (1 + ‖v - u‖) * maxwellian d R (2 * T) 1 u v) := by simp only [C]; ring

private theorem norm_fderiv_maxwellian_bound {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u₀ u : EuclideanSpace ℝ (Fin d)} (hu : ‖u - u₀‖ ≤ 1)
    {ρ Mρ Mdρ Mdu : ℝ} (hρ : |ρ| ≤ Mρ) {dρ : X →L[ℝ] ℝ} (hdρ : ‖dρ‖ ≤ Mdρ)
    {du : X →L[ℝ] EuclideanSpace ℝ (Fin d)} (hdu : ‖du‖ ≤ Mdu) (v : EuclideanSpace ℝ (Fin d)) :
    ‖(maxwellian d R T 1 u v) • dρ +
        ((maxwellian d R T ρ u v / (R * T)) • innerSL ℝ (v - u)).comp du‖ ≤
      ((Mdρ + Mρ * Mdu / (R * T)) * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * R * T)))) *
        ((1 + ‖v - u₀‖) * maxwellian d R (2 * T) 1 u₀ v) := by
  have hM1 : 0 ≤ maxwellian d R T 1 u v := maxwellian_nonneg hR.le hT.le zero_le_one u v
  have hvu : ‖v - u‖ ≤ 1 + ‖v - u₀‖ := by
    calc ‖v - u‖ = ‖(v - u₀) + (u₀ - u)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v - u₀‖ + ‖u₀ - u‖ := norm_add_le _ _
      _ = ‖v - u₀‖ + ‖u - u₀‖ := by rw [norm_sub_rev u₀ u]
      _ ≤ 1 + ‖v - u₀‖ := by linarith
  have h1le : (1 : ℝ) ≤ 1 + ‖v - u₀‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hM_env := maxwellian_envelope_bound hR hT hu v
  have hterm1 : ‖(maxwellian d R T 1 u v) • dρ‖ ≤
      Mdρ * (1 + ‖v - u₀‖) * maxwellian d R T 1 u v := by
    rw [norm_smul, Real.norm_of_nonneg hM1]
    have hMdρ : 0 ≤ Mdρ := (norm_nonneg _).trans hdρ
    calc maxwellian d R T 1 u v * ‖dρ‖ ≤ maxwellian d R T 1 u v * Mdρ := by gcongr
      _ ≤ maxwellian d R T 1 u v * (Mdρ * (1 + ‖v - u₀‖)) := by
          gcongr; exact le_mul_of_one_le_right hMdρ h1le
      _ = Mdρ * (1 + ‖v - u₀‖) * maxwellian d R T 1 u v := by ring
  have hterm2 : ‖((maxwellian d R T ρ u v / (R * T)) • innerSL ℝ (v - u)).comp du‖ ≤
      (Mρ * Mdu / (R * T)) * (1 + ‖v - u₀‖) * maxwellian d R T 1 u v := by
    have hcomp := ContinuousLinearMap.opNorm_comp_le
      ((maxwellian d R T ρ u v / (R * T)) • innerSL ℝ (v - u)) du
    have hsm : ‖(maxwellian d R T ρ u v / (R * T)) • innerSL ℝ (v - u)‖ =
        (|ρ| * maxwellian d R T 1 u v / (R * T)) * ‖v - u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hR hT),
        maxwellian_eq_mul_one d R T ρ u v, abs_mul, abs_of_nonneg hM1, innerSL_apply_norm]
    have hMdu : 0 ≤ Mdu := (norm_nonneg _).trans hdu
    have hMρ : 0 ≤ Mρ := (abs_nonneg _).trans hρ
    calc ‖((maxwellian d R T ρ u v / (R * T)) • innerSL ℝ (v - u)).comp du‖
        ≤ (|ρ| * maxwellian d R T 1 u v / (R * T)) * ‖v - u‖ * ‖du‖ := hsm ▸ hcomp
      _ ≤ (Mρ * maxwellian d R T 1 u v / (R * T)) * (1 + ‖v - u₀‖) * Mdu := by gcongr
      _ = (Mρ * Mdu / (R * T)) * (1 + ‖v - u₀‖) * maxwellian d R T 1 u v := by ring
  calc ‖(maxwellian d R T 1 u v) • dρ +
          ((maxwellian d R T ρ u v / (R * T)) • innerSL ℝ (v - u)).comp du‖
      ≤ ‖(maxwellian d R T 1 u v) • dρ‖ +
          ‖((maxwellian d R T ρ u v / (R * T)) • innerSL ℝ (v - u)).comp du‖ := norm_add_le _ _
    _ ≤ (Mdρ + Mρ * Mdu / (R * T)) * (1 + ‖v - u₀‖) * maxwellian d R T 1 u v := by
        nlinarith [hterm1, hterm2]
    _ ≤ (Mdρ + Mρ * Mdu / (R * T)) * (1 + ‖v - u₀‖) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * R * T)) *
            maxwellian d R (2 * T) 1 u₀ v) := by
        gcongr; exact mul_nonneg (add_nonneg ((norm_nonneg _).trans hdρ)
          (div_nonneg (mul_nonneg ((abs_nonneg _).trans hρ) ((norm_nonneg _).trans hdu))
            (mul_pos hR hT).le)) (by positivity)
    _ = _ := by ring

private lemma contDiffAt_eventually_local_bounds {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {x₀ : X} (hf : ContDiffAt ℝ 1 f x₀) :
    ∀ᶠ x in 𝓝 x₀, ‖f x - f x₀‖ ≤ 1 ∧ DifferentiableAt ℝ f x ∧
      ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f x₀‖ + 1 := by
  have h1 : ∀ᶠ x in 𝓝 x₀, ‖f x - f x₀‖ ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hf.continuousAt.tendsto 1 one_pos] with x hx
    exact (dist_eq_norm (f x) (f x₀) ▸ hx).le
  have h2 : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt one_ne_zero
  have h3 : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f x₀‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp
      (hf.continuousAt_fderiv one_ne_zero).tendsto 1 one_pos] with x hx
    rw [dist_eq_norm] at hx
    have := norm_sub_norm_le (fderiv ℝ f x) (fderiv ℝ f x₀)
    linarith
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 using ⟨hx1, hx2, hx3⟩

private lemma integrable_poly_mul_doubleTemp_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R)
    (hT : 0 < T) (u₀ : EuclideanSpace ℝ (Fin d)) {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_poly : ∃ C : ℝ, ∃ k : ℕ, ∀ v, |Φ v| ≤ C * (1 + ‖v‖) ^ k) :
    Integrable (fun v ↦ |Φ v| * (1 + ‖v - u₀‖) * maxwellian d R (2 * T) 1 u₀ v) := by
  obtain ⟨C, k, hCk⟩ := hΦ_poly
  refine ((integrable_one_add_norm_pow_mul_maxwellian (T := 2 * T) hR (by positivity)
    1 u₀ (k + 1)).const_mul (C * (1 + ‖u₀‖))).mono'
    ((hΦ_meas.norm.mul (by fun_prop : Continuous fun v ↦
      1 + ‖v - u₀‖).aestronglyMeasurable).mul
      (continuous_maxwellian d R (2 * T) 1 u₀).aestronglyMeasurable) (ae_of_all _ fun v ↦ ?_)
  have htri : 1 + ‖v - u₀‖ ≤ (1 + ‖u₀‖) * (1 + ‖v‖) := by
    have := norm_sub_le v u₀; nlinarith [norm_nonneg v, norm_nonneg u₀]
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg (Φ 0)).trans (hCk 0)
  have hM2 : 0 ≤ maxwellian d R (2 * T) 1 u₀ v :=
    maxwellian_nonneg hR.le (by positivity) zero_le_one u₀ v
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) hM2)]
  calc |Φ v| * (1 + ‖v - u₀‖) * maxwellian d R (2 * T) 1 u₀ v
      ≤ ((C * (1 + ‖v‖) ^ k) * ((1 + ‖u₀‖) * (1 + ‖v‖))) * maxwellian d R (2 * T) 1 u₀ v :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hCk v) htri (by positivity) (by positivity)) hM2
    _ = (C * (1 + ‖u₀‖)) * ((1 + ‖v‖) ^ (k + 1) * maxwellian d R (2 * T) 1 u₀ v) := by
        rw [pow_succ]; ring

/-- **Dominated Fréchet differentiation under `∫_v`** along general `C¹` trajectories
`ρ_fn, u_fn` on any normed space `X` (`hasFDerivAt_integral_of_dominated_of_fderiv_le`). -/
theorem hasFDerivAt_integral_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ρ_fn : X → ℝ} {u_fn : X → EuclideanSpace ℝ (Fin d)} {x₀ : X}
    (hρ : ContDiffAt ℝ 1 ρ_fn x₀) (hu : ContDiffAt ℝ 1 u_fn x₀)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_dom : Integrable (fun v ↦
      |Φ v| * (1 + ‖v - u_fn x₀‖) * maxwellian d R (2 * T) 1 (u_fn x₀) v)) :
    Integrable (fun v ↦ Φ v • fderiv ℝ (fun x ↦ maxwellian d R T (ρ_fn x) (u_fn x) v) x₀) ∧
      HasFDerivAt (fun x ↦ ∫ v, Φ v * maxwellian d R T (ρ_fn x) (u_fn x) v)
        (∫ v, Φ v • fderiv ℝ (fun x ↦ maxwellian d R T (ρ_fn x) (u_fn x) v) x₀) x₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((contDiffAt_eventually_local_bounds hρ).and (contDiffAt_eventually_local_bounds hu))
  let Mρ : ℝ := |ρ_fn x₀| + 1
  let K : ℝ := ((‖fderiv ℝ ρ_fn x₀‖ + 1) + Mρ * (‖fderiv ℝ u_fn x₀‖ + 1) / (R * T)) *
    ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * R * T)))
  let F : X → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦ Φ v * maxwellian d R T (ρ_fn x) (u_fn x) v
  let F' : X → EuclideanSpace ℝ (Fin d) → (X →L[ℝ] ℝ) := fun x v ↦
    Φ v • ((maxwellian d R T 1 (u_fn x) v) • fderiv ℝ ρ_fn x +
      ((maxwellian d R T (ρ_fn x) (u_fn x) v / (R * T)) • innerSL ℝ (v - u_fn x)).comp
        (fderiv ℝ u_fn x))
  have hdiff : ∀ x ∈ Metric.ball x₀ r, ∀ v, HasFDerivAt (fun y ↦ F y v) (F' x v) x :=
    fun x hx v ↦ let ⟨⟨_, hρd, _⟩, ⟨_, hud, _⟩⟩ := hball hx
      (hasFDerivAt_maxwellian_comp hR.ne' hT.ne' hρd.hasFDerivAt hud.hasFDerivAt v).const_mul
        (Φ v)
  have hF'x₀ : ∀ v, F' x₀ v = Φ v • fderiv ℝ (fun x ↦ maxwellian d R T (ρ_fn x) (u_fn x) v) x₀ :=
    fun v ↦ by simp only [F', (hasFDerivAt_maxwellian_comp hR.ne' hT.ne'
      (hρ.differentiableAt one_ne_zero).hasFDerivAt
      (hu.differentiableAt one_ne_zero).hasFDerivAt v).fderiv]
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    Filter.Eventually.of_forall fun x ↦
      hΦ_meas.mul (continuous_maxwellian d R T (ρ_fn x) (u_fn x)).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume :=
    integrable_base_of_dom hR hT (ρ_fn x₀) (u_fn x₀) hΦ_meas hΦ_dom
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume := by
    have hinner : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
        (innerSL ℝ (v - u_fn x₀)).comp (fderiv ℝ u_fn x₀)) :=
      ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
          (continuous_id.sub continuous_const)).clm_comp continuous_const
    have h1 : Continuous (fun v ↦ (maxwellian d R T 1 (u_fn x₀) v) • fderiv ℝ ρ_fn x₀) :=
      (continuous_maxwellian d R T 1 (u_fn x₀)).smul continuous_const
    have h2 : Continuous (fun v ↦ ((maxwellian d R T (ρ_fn x₀) (u_fn x₀) v / (R * T)) •
        innerSL ℝ (v - u_fn x₀)).comp (fderiv ℝ u_fn x₀)) :=
      (((continuous_maxwellian d R T (ρ_fn x₀) (u_fn x₀)).div_const (R * T)).smul hinner).congr
        fun v ↦ by ext δx; simp
    exact hΦ_meas.smul (h1.add h2).aestronglyMeasurable
  have h_bound : ∀ᵐ v ∂volume, ∀ x ∈ Metric.ball x₀ r,
      ‖F' x v‖ ≤ K * (|Φ v| * (1 + ‖v - u_fn x₀‖) * maxwellian d R (2 * T) 1 (u_fn x₀) v) := by
    refine ae_of_all _ fun v x hx ↦ ?_
    obtain ⟨⟨hρ1, _, hρ3⟩, ⟨hu1, _, hu3⟩⟩ := hball hx
    have hρ_abs : |ρ_fn x| ≤ Mρ := by
      have := norm_sub_norm_le (ρ_fn x) (ρ_fn x₀)
      simp only [Real.norm_eq_abs] at this hρ1; linarith
    dsimp only [F']; rw [norm_smul, Real.norm_eq_abs]
    calc |Φ v| * ‖_‖
        ≤ |Φ v| * (K * ((1 + ‖v - u_fn x₀‖) * maxwellian d R (2 * T) 1 (u_fn x₀) v)) :=
          mul_le_mul_of_nonneg_left
            (norm_fderiv_maxwellian_bound hR hT hu1 hρ_abs hρ3 hu3 v) (abs_nonneg _)
      _ = K * (|Φ v| * (1 + ‖v - u_fn x₀‖) * maxwellian d R (2 * T) 1 (u_fn x₀) v) := by ring
  have hF'x₀_int : Integrable (F' x₀) volume := (hΦ_dom.const_mul K).mono' hF'_meas
    (h_bound.mono fun v hv ↦ hv x₀ (Metric.mem_ball_self hr))
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ hr) hF_meas hF_int hF'_meas h_bound (hΦ_dom.const_mul K)
    (ae_of_all _ fun v x hx ↦ hdiff x hx v)
  simpa only [← hF'x₀] using ⟨hF'x₀_int, hfderiv⟩

/-- Dominated Fréchet differentiation under `∫_v` for polynomial-growth observables `Φ`. -/
theorem hasFDerivAt_integral_poly_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ρ_fn : X → ℝ} {u_fn : X → EuclideanSpace ℝ (Fin d)} {x₀ : X}
    (hρ : ContDiffAt ℝ 1 ρ_fn x₀) (hu : ContDiffAt ℝ 1 u_fn x₀)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_poly : ∃ C : ℝ, ∃ k : ℕ, ∀ v, |Φ v| ≤ C * (1 + ‖v‖) ^ k) :
    Integrable (fun v ↦ Φ v • fderiv ℝ (fun x ↦ maxwellian d R T (ρ_fn x) (u_fn x) v) x₀) ∧
      HasFDerivAt (fun x ↦ ∫ v, Φ v * maxwellian d R T (ρ_fn x) (u_fn x) v)
        (∫ v, Φ v • fderiv ℝ (fun x ↦ maxwellian d R T (ρ_fn x) (u_fn x) v) x₀) x₀ :=
  hasFDerivAt_integral_mul_maxwellian hR hT hρ hu hΦ_meas
    (integrable_poly_mul_doubleTemp_maxwellian hR hT (u_fn x₀) hΦ_meas hΦ_poly)

/-- Directional/coordinate derivative commutation under `∫_v` for polynomial-growth
observables `Φ`. -/
theorem fderiv_integral_poly_mul_maxwellian_apply {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ρ_fn : X → ℝ} {u_fn : X → EuclideanSpace ℝ (Fin d)} {x₀ : X}
    (hρ : ContDiffAt ℝ 1 ρ_fn x₀) (hu : ContDiffAt ℝ 1 u_fn x₀)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_poly : ∃ C : ℝ, ∃ k : ℕ, ∀ v, |Φ v| ≤ C * (1 + ‖v‖) ^ k) (δx : X) :
    fderiv ℝ (fun x ↦ ∫ v, Φ v * maxwellian d R T (ρ_fn x) (u_fn x) v) x₀ δx =
      ∫ v, Φ v * fderiv ℝ (fun x ↦ maxwellian d R T (ρ_fn x) (u_fn x) v) x₀ δx := by
  obtain ⟨hint, hfderiv⟩ := hasFDerivAt_integral_poly_mul_maxwellian hR hT hρ hu hΦ_meas hΦ_poly
  rw [hfderiv.fderiv, ContinuousLinearMap.integral_apply hint]; rfl

/-- **Dominated differentiation under `∫_v`** along a 1D `C¹` trajectory
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem hasDerivAt_integral_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {ρ_fn : ℝ → ℝ} {u_fn : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hρ : ContDiffAt ℝ 1 ρ_fn t₀) (hu : ContDiffAt ℝ 1 u_fn t₀)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_dom : Integrable (fun v ↦
      |Φ v| * (1 + ‖v - u_fn t₀‖) * maxwellian d R (2 * T) 1 (u_fn t₀) v)) :
    Integrable (fun v ↦ Φ v * deriv (fun t ↦ maxwellian d R T (ρ_fn t) (u_fn t) v) t₀) ∧
      HasDerivAt (fun t ↦ ∫ v, Φ v * maxwellian d R T (ρ_fn t) (u_fn t) v)
        (∫ v, Φ v * deriv (fun t ↦ maxwellian d R T (ρ_fn t) (u_fn t) v) t₀) t₀ := by
  obtain ⟨hint, hfderiv⟩ := hasFDerivAt_integral_mul_maxwellian hR hT hρ hu hΦ_meas hΦ_dom
  have hint' : Integrable
      (fun v ↦ Φ v * deriv (fun t ↦ maxwellian d R T (ρ_fn t) (u_fn t) v) t₀) volume := by
    refine (hint.apply_continuousLinearMap (1 : ℝ)).congr (ae_of_all _ fun v ↦ ?_)
    dsimp only; rw [smul_apply, smul_eq_mul, fderiv_apply_one_eq_deriv]
  have heq : (∫ v, Φ v • fderiv ℝ (fun t ↦ maxwellian d R T (ρ_fn t) (u_fn t) v) t₀) 1 =
      ∫ v, Φ v * deriv (fun t ↦ maxwellian d R T (ρ_fn t) (u_fn t) v) t₀ := by
    rw [ContinuousLinearMap.integral_apply hint]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only; rw [smul_apply, smul_eq_mul, fderiv_apply_one_eq_deriv]
  exact ⟨hint', heq ▸ hfderiv.hasDerivAt⟩

/-- Dominated 1D differentiation under `∫_v` for polynomial-growth observables `Φ`. -/
theorem hasDerivAt_integral_poly_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {ρ_fn : ℝ → ℝ} {u_fn : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hρ : ContDiffAt ℝ 1 ρ_fn t₀) (hu : ContDiffAt ℝ 1 u_fn t₀)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_poly : ∃ C : ℝ, ∃ k : ℕ, ∀ v, |Φ v| ≤ C * (1 + ‖v‖) ^ k) :
    Integrable (fun v ↦ Φ v * deriv (fun t ↦ maxwellian d R T (ρ_fn t) (u_fn t) v) t₀) ∧
      HasDerivAt (fun t ↦ ∫ v, Φ v * maxwellian d R T (ρ_fn t) (u_fn t) v)
        (∫ v, Φ v * deriv (fun t ↦ maxwellian d R T (ρ_fn t) (u_fn t) v) t₀) t₀ :=
  hasDerivAt_integral_mul_maxwellian hR hT hρ hu hΦ_meas
    (integrable_poly_mul_doubleTemp_maxwellian hR hT (u_fn t₀) hΦ_meas hΦ_poly)

end Derivatives

/-! ### 4. First-order Chapman–Enskog stress moments and `(T1a)` / `(T1b)` -/

section ChapmanEnskogMoments

/-- Mass-variation term `A₁` in the Chapman–Enskog velocity-advection decomposition
(`\eqref{T12}`, lines 438–439). -/
def cePartA1 (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (gradYρ : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ l : Fin d, v l * (maxwellian d R T ρ u v / ρ) * gradYρ l

/-- Unfolding lemma for `cePartA1`. -/
theorem cePartA1_def (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (gradYρ : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    cePartA1 d R T ρ u gradYρ v =
      ∑ l : Fin d, v l * (maxwellian d R T ρ u v / ρ) * gradYρ l := rfl

/-- Velocity-variation term `A₂` in the Chapman–Enskog velocity-advection decomposition
(`\eqref{T12}`, lines 438–439), where `jacYu m l = ∂_{y_l} u_m`. -/
def cePartA2 (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (jacYu : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ l : Fin d, ∑ m : Fin d,
    (v l * (v m - u m) / (R * T)) * maxwellian d R T ρ u v * jacYu m l

/-- Unfolding lemma for `cePartA2`. -/
theorem cePartA2_def (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (jacYu : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    cePartA2 d R T ρ u jacYu v =
      ∑ l : Fin d, ∑ m : Fin d,
        (v l * (v m - u m) / (R * T)) * maxwellian d R T ρ u v * jacYu m l := rfl

/-- Exact advection-derivative decomposition (`\eqref{T12}`, lines 433–442):
`∑_l v_l ∂_{y_l} M = A₁ + A₂`. -/
theorem sum_coord_mul_partialDeriv_maxwellian_eq {d : ℕ} {R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    {ρ_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {u_fn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y₀ : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ ρ_fn y₀) (hu : DifferentiableAt ℝ u_fn y₀)
    (hρ0 : ρ_fn y₀ ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ l : Fin d, v l * fderiv ℝ (fun y ↦ maxwellian d R T (ρ_fn y) (u_fn y) v) y₀
        (EuclideanSpace.single l 1) =
      cePartA1 d R T (ρ_fn y₀) (u_fn y₀) (fun l ↦ fderiv ℝ ρ_fn y₀ (EuclideanSpace.single l 1)) v +
        cePartA2 d R T (ρ_fn y₀) (u_fn y₀)
          (Matrix.of fun m l ↦ fderiv ℝ u_fn y₀ (EuclideanSpace.single l 1) m) v := by
  have hterm : ∀ l : Fin d,
      v l * fderiv ℝ (fun y ↦ maxwellian d R T (ρ_fn y) (u_fn y) v) y₀
          (EuclideanSpace.single l 1) =
        v l * (maxwellian d R T (ρ_fn y₀) (u_fn y₀) v / ρ_fn y₀) *
            fderiv ℝ ρ_fn y₀ (EuclideanSpace.single l 1) +
          ∑ m : Fin d, (v l * (v m - u_fn y₀ m) / (R * T)) *
            maxwellian d R T (ρ_fn y₀) (u_fn y₀) v *
            fderiv ℝ u_fn y₀ (EuclideanSpace.single l 1) m := by
    intro l
    rw [maxwellian_partialDeriv_chain hR hT hρ hu v l,
      (hasDerivAt_maxwellian_density_div hρ0 R T (u_fn y₀) v).deriv]
    have hvel : ∀ m : Fin d,
        fderiv ℝ (fun w ↦ maxwellian d R T (ρ_fn y₀) w v) (u_fn y₀)
            (EuclideanSpace.single m 1) =
          ((v m - u_fn y₀ m) / (R * T)) * maxwellian d R T (ρ_fn y₀) (u_fn y₀) v :=
      fun m ↦ fderiv_maxwellian_vel_single hR hT (ρ_fn y₀) (u_fn y₀) v m
    simp_rw [hvel, mul_add, Finset.mul_sum]
    congr 1; · ring
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  simp_rw [hterm, Finset.sum_add_distrib, cePartA1_def, cePartA2_def, Matrix.of_apply]

/-- Second-order velocity moment `\tilde A₁ = ⟨(v_j - u_j)(v_i - u_i) A₁⟩` (lines 447–456). -/
def ceMomentTildeA1 (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (gradYρ : Fin d → ℝ) (i j : Fin d) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d), (v j - u j) * (v i - u i) * cePartA1 d R T ρ u gradYρ v

/-- Unfolding lemma for `ceMomentTildeA1`. -/
theorem ceMomentTildeA1_def (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (gradYρ : Fin d → ℝ) (i j : Fin d) :
    ceMomentTildeA1 d R T ρ u gradYρ i j =
      ∫ v : EuclideanSpace ℝ (Fin d),
        (v j - u j) * (v i - u i) * cePartA1 d R T ρ u gradYρ v := rfl

/-- Second-order velocity moment `\tilde A₂ = ⟨(v_j - u_j)(v_i - u_i) A₂⟩` (lines 447–463). -/
def ceMomentTildeA2 (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (jacYu : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d), (v j - u j) * (v i - u i) * cePartA2 d R T ρ u jacYu v

/-- Unfolding lemma for `ceMomentTildeA2`. -/
theorem ceMomentTildeA2_def (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (jacYu : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ceMomentTildeA2 d R T ρ u jacYu i j =
      ∫ v : EuclideanSpace ℝ (Fin d),
        (v j - u j) * (v i - u i) * cePartA2 d R T ρ u jacYu v := rfl

/-- Time-derivative stress moment `\tilde A₃` (lines 482–488). -/
def ceMomentTildeA3 (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (dtρ : ℝ) (dtu : Fin d → ℝ) (i j : Fin d) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d),
    (v j - u j) * (v i - u i) *
      ((maxwellian d R T ρ u v / ρ) * dtρ +
        ∑ m : Fin d, ((v m - u m) / (R * T)) * maxwellian d R T ρ u v * dtu m)

/-- Unfolding lemma for `ceMomentTildeA3`. -/
theorem ceMomentTildeA3_def (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (dtρ : ℝ) (dtu : Fin d → ℝ) (i j : Fin d) :
    ceMomentTildeA3 d R T ρ u dtρ dtu i j =
      ∫ v : EuclideanSpace ℝ (Fin d),
        (v j - u j) * (v i - u i) *
          ((maxwellian d R T ρ u v / ρ) * dtρ +
            ∑ m : Fin d, ((v m - u m) / (R * T)) * maxwellian d R T ρ u v * dtu m) := rfl

/-- Macroscopic spatial-derivative stress moment `\tilde A₄` (lines 494–498). -/
def ceMomentTildeA4 (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (gradXρ : Fin d → ℝ) (jacXu : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d),
    (v j - u j) * (v i - u i) * (cePartA1 d R T ρ u gradXρ v + cePartA2 d R T ρ u jacXu v)

/-- Unfolding lemma for `ceMomentTildeA4`. -/
theorem ceMomentTildeA4_def (d : ℕ) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (gradXρ : Fin d → ℝ) (jacXu : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ceMomentTildeA4 d R T ρ u gradXρ jacXu i j =
      ∫ v : EuclideanSpace ℝ (Fin d),
        (v j - u j) * (v i - u i) *
          (cePartA1 d R T ρ u gradXρ v + cePartA2 d R T ρ u jacXu v) := rfl

private lemma abs_coord_sub_le_mul {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v i - w i| ≤ (1 + ‖w‖) * (1 + ‖v‖) := by
  have h1 : |v i - w i| = ‖(v - w) i‖ := by rw [Real.norm_eq_abs]; rfl
  have h2 := h1 ▸ PiLp.norm_apply_le (v - w) i
  have h3 := norm_sub_le v w
  nlinarith [norm_nonneg v, norm_nonneg w]

private lemma poly_bound_centeredSq {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ v : EuclideanSpace ℝ (Fin d),
      |(v j - w j) * (v i - w i)| ≤ C * (1 + ‖v‖) ^ k := by
  refine ⟨(1 + ‖w‖) ^ 2, 2, fun v ↦ ?_⟩
  rw [abs_mul]
  calc |v j - w j| * |v i - w i|
      ≤ ((1 + ‖w‖) * (1 + ‖v‖)) * ((1 + ‖w‖) * (1 + ‖v‖)) :=
        mul_le_mul (abs_coord_sub_le_mul v w j) (abs_coord_sub_le_mul v w i)
          (abs_nonneg _) (by positivity)
    _ = (1 + ‖w‖) ^ 2 * (1 + ‖v‖) ^ 2 := by ring

private lemma poly_bound_centeredSq_mul_vel {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (i j l : Fin d) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ v : EuclideanSpace ℝ (Fin d),
      |(v j - w j) * (v i - w i) * v l| ≤ C * (1 + ‖v‖) ^ k := by
  refine ⟨(1 + ‖w‖) ^ 2, 3, fun v ↦ ?_⟩
  have hl : |v l| ≤ 1 + ‖v‖ := by
    have := PiLp.norm_apply_le v l; rw [Real.norm_eq_abs] at this; linarith
  rw [abs_mul, abs_mul]
  calc |v j - w j| * |v i - w i| * |v l|
      ≤ ((1 + ‖w‖) * (1 + ‖v‖)) * ((1 + ‖w‖) * (1 + ‖v‖)) * (1 + ‖v‖) := by
        gcongr
        · exact abs_coord_sub_le_mul v w j
        · exact abs_coord_sub_le_mul v w i
    _ = (1 + ‖w‖) ^ 2 * (1 + ‖v‖) ^ 3 := by ring

private theorem integrable_centered_monomial_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R)
    (hT : 0 < T) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {n : ℕ} (idx : Fin n → Fin d) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (∏ r : Fin n, (v (idx r) - u (idx r))) * maxwellian d R T ρ u v) := by
  refine integrable_poly_mul_maxwellian hR hT ρ u (by fun_prop)
    ⟨(1 + ‖u‖) ^ n, n, fun v ↦ ?_⟩
  rw [Finset.abs_prod]
  calc ∏ r : Fin n, |v (idx r) - u (idx r)|
      ≤ ∏ _r : Fin n, ((1 + ‖u‖) * (1 + ‖v‖)) :=
        Finset.prod_le_prod₀ (fun r _ ↦ abs_nonneg _)
          (fun r _ ↦ abs_coord_sub_le_mul v u (idx r))
    _ = (1 + ‖u‖) ^ n * (1 + ‖v‖) ^ n := by simp [mul_pow]

private lemma integrable_centered2 {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (j i : Fin d) :
    Integrable (fun v ↦ (v j - u j) * (v i - u i) * maxwellian d R T ρ u v) := by
  simpa [Fin.prod_univ_two, mul_assoc] using
    integrable_centered_monomial_mul_maxwellian hR hT ρ u ![j, i]

private lemma integrable_centered3 {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (j i m : Fin d) :
    Integrable (fun v ↦ (v j - u j) * (v i - u i) * (v m - u m) * maxwellian d R T ρ u v) := by
  simpa [Fin.prod_univ_three, mul_assoc] using
    integrable_centered_monomial_mul_maxwellian hR hT ρ u ![j, i, m]

private lemma integrable_centered4 {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (j i m l : Fin d) :
    Integrable (fun v ↦
      (v j - u j) * (v i - u i) * (v m - u m) * (v l - u l) * maxwellian d R T ρ u v) := by
  simpa [Fin.prod_univ_four, mul_assoc] using
    integrable_centered_monomial_mul_maxwellian hR hT ρ u ![j, i, m, l]

private theorem integral_centered_triple_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R)
    (hT : 0 < T) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i₁ i₂ i₃ : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d),
      (v i₁ - u i₁) * (v i₂ - u i₂) * (v i₃ - u i₃) * maxwellian d R T ρ u v) = 0 := by
  rw [integral_mul_maxwellian hR hT ρ u
    (fun v ↦ (v i₁ - u i₁) * (v i₂ - u i₂) * (v i₃ - u i₃))]
  have hodd := TauCeti.Probability.integral_prod_sub_multivariateGaussian_eq_zero_of_odd
    u ((R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) (Finset.univ : Finset (Fin 3))
    ![i₁, i₂, i₃] (by decide)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
      (v i₁ - u i₁) * (v i₂ - u i₂) * (v i₃ - u i₃)) =
      fun v ↦ ∏ k : Fin 3, (v (![i₁, i₂, i₃] k) - u (![i₁, i₂, i₃] k)) := by
    funext v; simp [Fin.prod_univ_three, mul_assoc]
  rw [heq, hodd, mul_zero]

private theorem integral_centered_quad_mul_maxwellian {d : ℕ} {R T : ℝ} (hR : 0 < R)
    (hT : 0 < T) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (j i m l : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d),
      (v j - u j) * (v i - u i) * (v m - u m) * (v l - u l) * maxwellian d R T ρ u v) =
      ρ * (R * T) ^ 2 *
        ((if i = j then 1 else 0) * (if m = l then 1 else 0) +
          (if i = m then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = m then 1 else 0)) := by
  let S : Matrix (Fin d) (Fin d) ℝ := (R * T) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS : S.PosSemidef := (isotropicCovariance_posDef hR hT).posSemidef
  rw [integral_mul_maxwellian hR hT ρ u
    (fun v ↦ (v j - u j) * (v i - u i) * (v m - u m) * (v l - u l)),
    TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian u hS j i m l]
  have hδ : ∀ a b : Fin d, S a b = (R * T) * (if a = b then 1 else 0) := fun a b ↦ by
    simp [S, Matrix.one_apply]
  rw [hδ j i, hδ m l, hδ j m, hδ i l, hδ j l, hδ i m]; simp only [eq_comm (a := j)]; ring

private theorem integrable_cePartA1_weighted {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (gradρ : Fin d → ℝ) (i j : Fin d) :
    Integrable (fun v ↦ (v j - u j) * (v i - u i) * cePartA1 d R T ρ u gradρ v) := by
  have heq : (fun v ↦ (v j - u j) * (v i - u i) * cePartA1 d R T ρ u gradρ v) =
      fun v ↦ ∑ l : Fin d, (gradρ l / ρ) *
        (((v j - u j) * (v i - u i) * (v l - u l) * maxwellian d R T ρ u v) +
          u l * ((v j - u j) * (v i - u i) * maxwellian d R T ρ u v)) := by
    funext v; simp only [cePartA1_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  exact heq ▸ integrable_finsetSum _ fun l _ ↦
    ((integrable_centered3 hR hT ρ u j i l).fun_add
      ((integrable_centered2 hR hT ρ u j i).const_mul (u l))).const_mul _

private theorem integrable_cePartA2_weighted {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (jacu : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Integrable (fun v ↦ (v j - u j) * (v i - u i) * cePartA2 d R T ρ u jacu v) := by
  have heq : (fun v ↦ (v j - u j) * (v i - u i) * cePartA2 d R T ρ u jacu v) =
      fun v ↦ ∑ l : Fin d, ∑ m : Fin d, (jacu m l / (R * T)) *
        (((v j - u j) * (v i - u i) * (v m - u m) * (v l - u l) * maxwellian d R T ρ u v) +
          u l * ((v j - u j) * (v i - u i) * (v m - u m) * maxwellian d R T ρ u v)) := by
    funext v; simp only [cePartA2_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  exact heq ▸ integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦
    ((integrable_centered4 hR hT ρ u j i m l).fun_add
      ((integrable_centered3 hR hT ρ u j i m).const_mul (u l))).const_mul _

private theorem integrable_ceTime_weighted {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (dtρ : ℝ) (dtu : Fin d → ℝ) (i j : Fin d) :
    Integrable (fun v ↦ (v j - u j) * (v i - u i) *
      ((maxwellian d R T ρ u v / ρ) * dtρ +
        ∑ m : Fin d, ((v m - u m) / (R * T)) * maxwellian d R T ρ u v * dtu m)) := by
  have heq : (fun v ↦ (v j - u j) * (v i - u i) * ((maxwellian d R T ρ u v / ρ) * dtρ +
        ∑ m : Fin d, ((v m - u m) / (R * T)) * maxwellian d R T ρ u v * dtu m)) =
      fun v ↦ (dtρ / ρ) * ((v j - u j) * (v i - u i) * maxwellian d R T ρ u v) +
        ∑ m : Fin d, (dtu m / (R * T)) *
          ((v j - u j) * (v i - u i) * (v m - u m) * maxwellian d R T ρ u v) := by
    funext v; rw [mul_add, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
  exact heq ▸ ((integrable_centered2 hR hT ρ u j i).const_mul _).fun_add
    (integrable_finsetSum _ fun m _ ↦ (integrable_centered3 hR hT ρ u j i m).const_mul _)

/-- Exact closed form for `\tilde A₁` (lines 451–456):
`\tilde A₁ = (∑_ℓ ∂_{y_ℓ} ρ · u_ℓ) R T δ_{ij}` for `0 < R`, `0 < T`, and `ρ ≠ 0`. -/
theorem ceMomentTildeA1_eq {d : ℕ} {R T ρ : ℝ} (hR : 0 < R) (hT : 0 < T) (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (gradYρ : Fin d → ℝ) (i j : Fin d) :
    ceMomentTildeA1 d R T ρ u gradYρ i j =
      (∑ l : Fin d, gradYρ l * u l) * R * T * (if i = j then 1 else 0) := by
  rw [ceMomentTildeA1_def]
  have heq : (fun v ↦ (v j - u j) * (v i - u i) * cePartA1 d R T ρ u gradYρ v) =
      fun v ↦ ∑ l : Fin d, (gradYρ l / ρ) *
        (((v j - u j) * (v i - u i) * (v l - u l) * maxwellian d R T ρ u v) +
          u l * ((v j - u j) * (v i - u i) * maxwellian d R T ρ u v)) := by
    funext v; simp only [cePartA1_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq, integral_finsetSum _ fun l _ ↦ ((integrable_centered3 hR hT ρ u j i l).fun_add
    ((integrable_centered2 hR hT ρ u j i).const_mul (u l))).const_mul _]
  simp only [integral_const_mul]
  have hterm : ∀ l : Fin d, (gradYρ l / ρ) * ∫ v : EuclideanSpace ℝ (Fin d),
      ((v j - u j) * (v i - u i) * (v l - u l) * maxwellian d R T ρ u v +
        u l * ((v j - u j) * (v i - u i) * maxwellian d R T ρ u v)) =
      (gradYρ l * u l) * R * T * (if i = j then 1 else 0) := fun l ↦ by
    rw [integral_add (integrable_centered3 hR hT ρ u j i l)
        ((integrable_centered2 hR hT ρ u j i).const_mul (u l)),
      integral_centered_triple_mul_maxwellian hR hT ρ u j i l, zero_add,
      integral_const_mul, ← leadingStressTensor_def, leadingStressTensor_eq hR hT ρ u i j]
    field_simp [hρ]
  simp_rw [hterm, ← Finset.sum_mul]

/-- Exact closed form for `\tilde A₂` in Kronecker-delta form (lines 457–463). -/
theorem ceMomentTildeA2_eq {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (jacYu : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ceMomentTildeA2 d R T ρ u jacYu i j =
      (∑ l : Fin d, ∑ m : Fin d,
        jacYu m l * ((if i = j then 1 else 0) * (if m = l then 1 else 0) +
          (if i = m then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = m then 1 else 0))) * (ρ * R * T) := by
  rw [ceMomentTildeA2_def]
  have heq : (fun v ↦ (v j - u j) * (v i - u i) * cePartA2 d R T ρ u jacYu v) =
      fun v ↦ ∑ l : Fin d, ∑ m : Fin d, (jacYu m l / (R * T)) *
        (((v j - u j) * (v i - u i) * (v m - u m) * (v l - u l) * maxwellian d R T ρ u v) +
          u l * ((v j - u j) * (v i - u i) * (v m - u m) * maxwellian d R T ρ u v)) := by
    funext v; simp only [cePartA2_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hint : ∀ l m : Fin d, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (jacYu m l / (R * T)) *
      ((v j - u j) * (v i - u i) * (v m - u m) * (v l - u l) * maxwellian d R T ρ u v +
        u l * ((v j - u j) * (v i - u i) * (v m - u m) * maxwellian d R T ρ u v))) :=
    fun l m ↦ ((integrable_centered4 hR hT ρ u j i m l).fun_add
      ((integrable_centered3 hR hT ρ u j i m).const_mul (u l))).const_mul _
  rw [heq, integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hint l m]
  have hinner : ∀ l : Fin d,
      (∫ v : EuclideanSpace ℝ (Fin d), ∑ m : Fin d, (jacYu m l / (R * T)) *
        ((v j - u j) * (v i - u i) * (v m - u m) * (v l - u l) * maxwellian d R T ρ u v +
          u l * ((v j - u j) * (v i - u i) * (v m - u m) * maxwellian d R T ρ u v))) =
      ∑ m : Fin d, jacYu m l * ((if i = j then 1 else 0) * (if m = l then 1 else 0) +
        (if i = m then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = m then 1 else 0)) * (ρ * R * T) := fun l ↦ by
    rw [integral_finsetSum _ fun m _ ↦ hint l m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, integral_add (integrable_centered4 hR hT ρ u j i m l)
        ((integrable_centered3 hR hT ρ u j i m).const_mul (u l)),
      integral_centered_quad_mul_maxwellian hR hT ρ u j i m l, integral_const_mul,
      integral_centered_triple_mul_maxwellian hR hT ρ u j i m, mul_zero, add_zero]
    field_simp [hR.ne', hT.ne']
  simp_rw [hinner, ← Finset.sum_mul]

/-- Simplified entrywise form of `\tilde A₂` after contracting the Kronecker deltas:
`ρ R T (jacYu i j + jacYu j i + δ_{ij} · trace jacYu)`. -/
theorem ceMomentTildeA2_eq_simplified {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (jacYu : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ceMomentTildeA2 d R T ρ u jacYu i j =
      (ρ * R * T) * (jacYu i j + jacYu j i + (if i = j then 1 else 0) * jacYu.trace) := by
  rw [ceMomentTildeA2_eq hR hT ρ u jacYu i j]
  have h1 : (∑ l : Fin d, ∑ m : Fin d,
      jacYu m l * ((if i = j then 1 else 0) * (if m = l then 1 else 0))) =
      (if i = j then 1 else 0) * jacYu.trace := by
    simp [Matrix.trace, Matrix.diag, Finset.mul_sum]
  have h2 : (∑ l : Fin d, ∑ m : Fin d,
      jacYu m l * ((if i = m then 1 else 0) * (if j = l then 1 else 0))) = jacYu i j := by simp
  have h3 : (∑ l : Fin d, ∑ m : Fin d,
      jacYu m l * ((if i = l then 1 else 0) * (if j = m then 1 else 0))) = jacYu j i := by simp
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3]; ring

/-- Exact closed form for `\tilde A₃` (lines 482–488):
`\tilde A₃ = R T ∂_t ρ · δ_{ij} = ∂_t \tilde p · δ_{ij}` for `0 < R`, `0 < T`, and `ρ ≠ 0`. -/
theorem ceMomentTildeA3_eq {d : ℕ} {R T ρ : ℝ} (hR : 0 < R) (hT : 0 < T) (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (dtρ : ℝ) (dtu : Fin d → ℝ) (i j : Fin d) :
    ceMomentTildeA3 d R T ρ u dtρ dtu i j = R * T * dtρ * (if i = j then 1 else 0) := by
  rw [ceMomentTildeA3_def]
  have heq : (fun v ↦ (v j - u j) * (v i - u i) * ((maxwellian d R T ρ u v / ρ) * dtρ +
        ∑ m : Fin d, ((v m - u m) / (R * T)) * maxwellian d R T ρ u v * dtu m)) =
      fun v ↦ (dtρ / ρ) * ((v j - u j) * (v i - u i) * maxwellian d R T ρ u v) +
        ∑ m : Fin d, (dtu m / (R * T)) *
          ((v j - u j) * (v i - u i) * (v m - u m) * maxwellian d R T ρ u v) := by
    funext v; rw [mul_add, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hi2' := (integrable_centered2 hR hT ρ u j i).const_mul (dtρ / ρ)
  have hi3 : ∀ m : Fin d, Integrable (fun v ↦
      (dtu m / (R * T)) * ((v j - u j) * (v i - u i) * (v m - u m) * maxwellian d R T ρ u v)) :=
    fun m ↦ (integrable_centered3 hR hT ρ u j i m).const_mul _
  rw [heq, integral_add hi2' (integrable_finsetSum _ fun m _ ↦ hi3 m), integral_const_mul,
    ← leadingStressTensor_def, leadingStressTensor_eq hR hT ρ u i j,
    integral_finsetSum _ fun m _ ↦ hi3 m]
  have hzero : ∑ m : Fin d, ∫ v, (dtu m / (R * T)) *
      ((v j - u j) * (v i - u i) * (v m - u m) * maxwellian d R T ρ u v) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [integral_const_mul, integral_centered_triple_mul_maxwellian hR hT ρ u j i m, mul_zero]
  rw [hzero, add_zero]; field_simp [hρ]

/-- Exact closed form for `\tilde A₄` (lines 494–498) in every dimension `d : ℕ`. -/
theorem ceMomentTildeA4_eq {d : ℕ} {R T ρ : ℝ} (hR : 0 < R) (hT : 0 < T) (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (gradXρ : Fin d → ℝ)
    (jacXu : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ceMomentTildeA4 d R T ρ u gradXρ jacXu i j =
      (∑ l : Fin d, gradXρ l * u l) * R * T * (if i = j then 1 else 0) +
        (∑ l : Fin d, ∑ m : Fin d,
          jacXu m l * ((if i = j then 1 else 0) * (if m = l then 1 else 0) +
            (if i = m then 1 else 0) * (if j = l then 1 else 0) +
            (if i = l then 1 else 0) * (if j = m then 1 else 0))) * (ρ * R * T) := by
  rw [ceMomentTildeA4_def]
  have heq : (fun v ↦ (v j - u j) * (v i - u i) *
      (cePartA1 d R T ρ u gradXρ v + cePartA2 d R T ρ u jacXu v)) =
      fun v ↦ (v j - u j) * (v i - u i) * cePartA1 d R T ρ u gradXρ v +
        (v j - u j) * (v i - u i) * cePartA2 d R T ρ u jacXu v := funext fun v ↦ by ring
  rw [heq, integral_add (integrable_cePartA1_weighted hR hT ρ u gradXρ i j)
      (integrable_cePartA2_weighted hR hT ρ u jacXu i j),
    ← ceMomentTildeA1_def, ← ceMomentTildeA2_def,
    ceMomentTildeA1_eq hR hT hρ u gradXρ i j, ceMomentTildeA2_eq hR hT ρ u jacXu i j]

/-- Connecting dominated time-differentiation under `∫_v` to `\tilde A₃`. -/
theorem hasDerivAt_integral_centeredSq_mul_maxwellian_eq_tildeA3 {d : ℕ} {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) {ρ_fn : ℝ → ℝ} {u_fn : ℝ → EuclideanSpace ℝ (Fin d)}
    {t₀ : ℝ} (hρ : ContDiffAt ℝ 1 ρ_fn t₀) (hu : ContDiffAt ℝ 1 u_fn t₀)
    (hρ0 : ρ_fn t₀ ≠ 0) (i j : Fin d) :
    HasDerivAt
      (fun t ↦ ∫ v : EuclideanSpace ℝ (Fin d),
        (v j - u_fn t₀ j) * (v i - u_fn t₀ i) * maxwellian d R T (ρ_fn t) (u_fn t) v)
      (ceMomentTildeA3 d R T (ρ_fn t₀) (u_fn t₀) (deriv ρ_fn t₀) (fun m ↦ deriv u_fn t₀ m) i j)
      t₀ ∧
      ceMomentTildeA3 d R T (ρ_fn t₀) (u_fn t₀) (deriv ρ_fn t₀) (fun m ↦ deriv u_fn t₀ m) i j =
        R * T * deriv ρ_fn t₀ * (if i = j then 1 else 0) := by
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_poly_mul_maxwellian hR hT hρ hu (by fun_prop)
    (poly_bound_centeredSq (u_fn t₀) i j)
  have hρd := (hρ.differentiableAt one_ne_zero).hasDerivAt
  have hud := (hu.differentiableAt one_ne_zero).hasDerivAt
  have heq :
      (∫ v : EuclideanSpace ℝ (Fin d),
        (v j - u_fn t₀ j) * (v i - u_fn t₀ i) *
          deriv (fun t ↦ maxwellian d R T (ρ_fn t) (u_fn t) v) t₀) =
        ceMomentTildeA3 d R T (ρ_fn t₀) (u_fn t₀)
          (deriv ρ_fn t₀) (fun m ↦ deriv u_fn t₀ m) i j := by
    rw [ceMomentTildeA3_def]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [(hasDerivAt_maxwellian_comp hR.ne' hT.ne' hρd hud hρ0 v).deriv]
  exact ⟨heq ▸ hderiv,
    ceMomentTildeA3_eq hR hT hρ0 (u_fn t₀) (deriv ρ_fn t₀) (fun m ↦ deriv u_fn t₀ m) i j⟩

/-- Connecting dominated spatial differentiation under `∫_v` to `\tilde A₁ + \tilde A₂`. -/
theorem sum_fderiv_integral_centeredSq_mul_vel_maxwellian_eq_tildeA1_add_tildeA2 {d : ℕ}
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {ρ_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {u_fn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y₀ : EuclideanSpace ℝ (Fin d)}
    (hρ : ContDiffAt ℝ 1 ρ_fn y₀) (hu : ContDiffAt ℝ 1 u_fn y₀)
    (hρ0 : ρ_fn y₀ ≠ 0) (i j : Fin d) :
    (∑ l : Fin d, fderiv ℝ (fun y ↦ ∫ v : EuclideanSpace ℝ (Fin d),
        (v j - u_fn y₀ j) * (v i - u_fn y₀ i) * v l * maxwellian d R T (ρ_fn y) (u_fn y) v)
      y₀ (EuclideanSpace.single l 1)) =
      ceMomentTildeA1 d R T (ρ_fn y₀) (u_fn y₀)
        (fun l ↦ fderiv ℝ ρ_fn y₀ (EuclideanSpace.single l 1)) i j +
      ceMomentTildeA2 d R T (ρ_fn y₀) (u_fn y₀)
        (Matrix.of fun m l ↦ fderiv ℝ u_fn y₀ (EuclideanSpace.single l 1) m) i j := by
  have hterm : ∀ l : Fin d,
      fderiv ℝ (fun y ↦ ∫ v : EuclideanSpace ℝ (Fin d),
          (v j - u_fn y₀ j) * (v i - u_fn y₀ i) * v l * maxwellian d R T (ρ_fn y) (u_fn y) v)
        y₀ (EuclideanSpace.single l 1) =
        ∫ v : EuclideanSpace ℝ (Fin d),
          (v j - u_fn y₀ j) * (v i - u_fn y₀ i) * (v l * fderiv ℝ
            (fun y ↦ maxwellian d R T (ρ_fn y) (u_fn y) v) y₀ (EuclideanSpace.single l 1)) := by
    intro l
    rw [fderiv_integral_poly_mul_maxwellian_apply hR hT hρ hu (by fun_prop)
      (poly_bound_centeredSq_mul_vel (u_fn y₀) i j l)]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
  have hint_term : ∀ l : Fin d, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (v j - u_fn y₀ j) * (v i - u_fn y₀ i) * (v l * fderiv ℝ
        (fun y ↦ maxwellian d R T (ρ_fn y) (u_fn y) v) y₀ (EuclideanSpace.single l 1))) := by
    intro l
    obtain ⟨hint, _⟩ := hasFDerivAt_integral_poly_mul_maxwellian hR hT hρ hu (by fun_prop)
      (poly_bound_centeredSq_mul_vel (u_fn y₀) i j l)
    refine (hint.apply_continuousLinearMap (EuclideanSpace.single l 1)).congr
      (ae_of_all _ fun v ↦ ?_)
    dsimp only; rw [smul_apply, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← integral_finsetSum _ fun l _ ↦ hint_term l]
  have hsum_v : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ l : Fin d, (v j - u_fn y₀ j) * (v i - u_fn y₀ i) * (v l * fderiv ℝ
        (fun y ↦ maxwellian d R T (ρ_fn y) (u_fn y) v) y₀ (EuclideanSpace.single l 1))) =
      (v j - u_fn y₀ j) * (v i - u_fn y₀ i) * cePartA1 d R T (ρ_fn y₀) (u_fn y₀)
          (fun l ↦ fderiv ℝ ρ_fn y₀ (EuclideanSpace.single l 1)) v +
        (v j - u_fn y₀ j) * (v i - u_fn y₀ i) * cePartA2 d R T (ρ_fn y₀) (u_fn y₀)
          (Matrix.of fun m l ↦ fderiv ℝ u_fn y₀ (EuclideanSpace.single l 1) m) v := fun v ↦ by
    rw [← Finset.mul_sum, sum_coord_mul_partialDeriv_maxwellian_eq hR.ne' hT.ne'
      (hρ.differentiableAt one_ne_zero) (hu.differentiableAt one_ne_zero) hρ0 v, mul_add]
  simp_rw [hsum_v]
  rw [integral_add (integrable_cePartA1_weighted hR hT (ρ_fn y₀) (u_fn y₀) _ i j)
    (integrable_cePartA2_weighted hR hT (ρ_fn y₀) (u_fn y₀) _ i j),
    ← ceMomentTildeA1_def, ← ceMomentTildeA2_def]

/-- First-order Chapman–Enskog stress tensor entry `\mathcal{T}^{(1)}_{ij}`
(`\eqref{T1}`, lines 421–425). -/
def firstOrderStressTensor (d : ℕ) (R T eps tauHat alpha ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (dtρ : ℝ) (dtu : Fin d → ℝ)
    (gradXρ gradYρ : Fin d → ℝ) (jacXu jacYu : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : ℝ :=
  -(tauHat * eps) * ∫ v : EuclideanSpace ℝ (Fin d),
    (v j - u j) * (v i - u i) *
      (alpha * ((maxwellian d R T ρ u v / ρ) * dtρ +
          ∑ m : Fin d, ((v m - u m) / (R * T)) * maxwellian d R T ρ u v * dtu m +
          (cePartA1 d R T ρ u gradXρ v + cePartA2 d R T ρ u jacXu v)) +
        (cePartA1 d R T ρ u gradYρ v + cePartA2 d R T ρ u jacYu v))

/-- Unfolding lemma for `firstOrderStressTensor`. -/
theorem firstOrderStressTensor_def (d : ℕ) (R T eps tauHat alpha ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (dtρ : ℝ) (dtu : Fin d → ℝ)
    (gradXρ gradYρ : Fin d → ℝ) (jacXu jacYu : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    firstOrderStressTensor d R T eps tauHat alpha ρ u dtρ dtu gradXρ gradYρ jacXu jacYu i j =
      -(tauHat * eps) * ∫ v : EuclideanSpace ℝ (Fin d),
        (v j - u j) * (v i - u i) *
          (alpha * ((maxwellian d R T ρ u v / ρ) * dtρ +
              ∑ m : Fin d, ((v m - u m) / (R * T)) * maxwellian d R T ρ u v * dtu m +
              (cePartA1 d R T ρ u gradXρ v + cePartA2 d R T ρ u jacXu v)) +
            (cePartA1 d R T ρ u gradYρ v + cePartA2 d R T ρ u jacYu v)) := rfl

/-- Decomposition `\mathcal{T}^{(1)}_{ij} = -\hat{τ} ε (\tilde A₁ + \tilde A₂ +
α(\tilde A₃ + \tilde A₄))` (line 499). -/
theorem firstOrderStressTensor_eq_tilde_sum {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (eps tauHat alpha ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (dtρ : ℝ) (dtu : Fin d → ℝ)
    (gradXρ gradYρ : Fin d → ℝ) (jacXu jacYu : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    firstOrderStressTensor d R T eps tauHat alpha ρ u dtρ dtu gradXρ gradYρ jacXu jacYu i j =
      -(tauHat * eps) *
        (ceMomentTildeA1 d R T ρ u gradYρ i j + ceMomentTildeA2 d R T ρ u jacYu i j +
          alpha * (ceMomentTildeA3 d R T ρ u dtρ dtu i j +
            ceMomentTildeA4 d R T ρ u gradXρ jacXu i j)) := by
  rw [firstOrderStressTensor_def]
  have heq : (fun v ↦ (v j - u j) * (v i - u i) *
        (alpha * ((maxwellian d R T ρ u v / ρ) * dtρ +
            ∑ m : Fin d, ((v m - u m) / (R * T)) * maxwellian d R T ρ u v * dtu m +
            (cePartA1 d R T ρ u gradXρ v + cePartA2 d R T ρ u jacXu v)) +
          (cePartA1 d R T ρ u gradYρ v + cePartA2 d R T ρ u jacYu v))) =
      fun v ↦ ((v j - u j) * (v i - u i) * cePartA1 d R T ρ u gradYρ v +
          (v j - u j) * (v i - u i) * cePartA2 d R T ρ u jacYu v) +
        alpha * ((v j - u j) * (v i - u i) * ((maxwellian d R T ρ u v / ρ) * dtρ +
            ∑ m : Fin d, ((v m - u m) / (R * T)) * maxwellian d R T ρ u v * dtu m) +
          (v j - u j) * (v i - u i) *
            (cePartA1 d R T ρ u gradXρ v + cePartA2 d R T ρ u jacXu v)) := funext fun v ↦ by ring
  have h1 := integrable_cePartA1_weighted hR hT ρ u gradYρ i j
  have h2 := integrable_cePartA2_weighted hR hT ρ u jacYu i j
  have h3 := integrable_ceTime_weighted hR hT ρ u dtρ dtu i j
  have h4' : Integrable (fun v ↦ (v j - u j) * (v i - u i) *
      (cePartA1 d R T ρ u gradXρ v + cePartA2 d R T ρ u jacXu v)) :=
    ((integrable_cePartA1_weighted hR hT ρ u gradXρ i j).fun_add
      (integrable_cePartA2_weighted hR hT ρ u jacXu i j)).congr (ae_of_all _ fun v ↦ by ring)
  rw [heq, integral_add (h1.fun_add h2) ((h3.fun_add h4').const_mul alpha), integral_add h1 h2,
    integral_const_mul, integral_add h3 h4', ← ceMomentTildeA1_def, ← ceMomentTildeA2_def,
    ← ceMomentTildeA3_def, ← ceMomentTildeA4_def]

private lemma sum_grad_mul_eq_rho_mul_sum_div {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (g : Fin d → ℝ) :
    (∑ l : Fin d, g l * u l) = ρ * ∑ l : Fin d, (u l / ρ) * g l := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; field_simp [hρ]

/-- Exact entrywise formula for `\mathcal{T}^{(1)}_{ij}` (`\eqref{T1a}`, lines 501–507) for all
`d : ℕ`, `0 < R`, `0 < T`, and `ρ ≠ 0`. -/
theorem firstOrderStressTensor_eq {d : ℕ} {R T ρ : ℝ} (hR : 0 < R) (hT : 0 < T) (hρ : ρ ≠ 0)
    (eps tauHat alpha : ℝ) (u : EuclideanSpace ℝ (Fin d)) (dtρ : ℝ) (dtu : Fin d → ℝ)
    (gradXρ gradYρ : Fin d → ℝ) (jacXu jacYu : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    firstOrderStressTensor d R T eps tauHat alpha ρ u dtρ dtu gradXρ gradYρ jacXu jacYu i j =
      -(eps * tauHat * R * T * ρ) *
        (∑ l : Fin d, ∑ m : Fin d,
          jacYu m l * ((if i = j then 1 else 0) * (if m = l then 1 else 0) +
            (if i = m then 1 else 0) * (if j = l then 1 else 0) +
            (if i = l then 1 else 0) * (if j = m then 1 else 0)) +
          (if i = j then 1 else 0) * (∑ l : Fin d, (u l / ρ) * gradYρ l)) -
      (eps * alpha * tauHat) *
        ((R * T * dtρ) * (if i = j then 1 else 0) +
          (R * T * ρ) *
            (∑ l : Fin d, ∑ m : Fin d,
              jacXu m l * ((if i = j then 1 else 0) * (if m = l then 1 else 0) +
                (if i = m then 1 else 0) * (if j = l then 1 else 0) +
                (if i = l then 1 else 0) * (if j = m then 1 else 0)) +
              (if i = j then 1 else 0) * (∑ l : Fin d, (u l / ρ) * gradXρ l))) := by
  rw [firstOrderStressTensor_eq_tilde_sum hR hT, ceMomentTildeA1_eq hR hT hρ,
    ceMomentTildeA2_eq hR hT, ceMomentTildeA3_eq hR hT hρ, ceMomentTildeA4_eq hR hT hρ,
    sum_grad_mul_eq_rho_mul_sum_div hρ u gradYρ, sum_grad_mul_eq_rho_mul_sum_div hρ u gradXρ]
  ring

/-- Microscopic spatial contribution `\mathcal{T}^{(1,1)}` in `\eqref{T1b}` (lines 512–514). -/
def firstOrderStressTensorMicro (d : ℕ) (R T eps tauHat ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (gradYρ : Fin d → ℝ)
    (jacYu : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(eps * tauHat * R * T * ρ) •
    (jacYu + jacYu.transpose +
      (jacYu.trace + ∑ l : Fin d, (u l / ρ) * gradYρ l) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Unfolding lemma for `firstOrderStressTensorMicro`. -/
theorem firstOrderStressTensorMicro_def (d : ℕ) (R T eps tauHat ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (gradYρ : Fin d → ℝ)
    (jacYu : Matrix (Fin d) (Fin d) ℝ) :
    firstOrderStressTensorMicro d R T eps tauHat ρ u gradYρ jacYu =
      -(eps * tauHat * R * T * ρ) •
        (jacYu + jacYu.transpose +
          (jacYu.trace + ∑ l : Fin d, (u l / ρ) * gradYρ l) •
            (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- Macroscopic time-and-space contribution `\mathcal{T}^{(1,2)}` in `\eqref{T1b}`
(lines 515–518), using `\partial_t \tilde{p} = R T \partial_t \tilde{\rho}`. -/
def firstOrderStressTensorMacro (d : ℕ) (R T eps tauHat alpha ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (dtρ : ℝ) (gradXρ : Fin d → ℝ)
    (jacXu : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(eps * alpha * tauHat) •
    ((R * T * dtρ) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      (R * T * ρ) •
        (jacXu + jacXu.transpose +
          (jacXu.trace + ∑ l : Fin d, (u l / ρ) * gradXρ l) •
            (1 : Matrix (Fin d) (Fin d) ℝ)))

/-- Unfolding lemma for `firstOrderStressTensorMacro`. -/
theorem firstOrderStressTensorMacro_def (d : ℕ) (R T eps tauHat alpha ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (dtρ : ℝ) (gradXρ : Fin d → ℝ)
    (jacXu : Matrix (Fin d) (Fin d) ℝ) :
    firstOrderStressTensorMacro d R T eps tauHat alpha ρ u dtρ gradXρ jacXu =
      -(eps * alpha * tauHat) •
        ((R * T * dtρ) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          (R * T * ρ) •
            (jacXu + jacXu.transpose +
              (jacXu.trace + ∑ l : Fin d, (u l / ρ) * gradXρ l) •
                (1 : Matrix (Fin d) (Fin d) ℝ))) := rfl

/-- Matrix form `\mathcal{T}^{(1)} = \mathcal{T}^{(1,1)} + \mathcal{T}^{(1,2)}` (`\eqref{T1b}`,
lines 511–518) for all `d : ℕ`, `0 < R`, `0 < T`, and `ρ ≠ 0`. -/
theorem firstOrderStressTensor_matrix_eq {d : ℕ} {R T ρ : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hρ : ρ ≠ 0) (eps tauHat alpha : ℝ) (u : EuclideanSpace ℝ (Fin d)) (dtρ : ℝ)
    (dtu : Fin d → ℝ) (gradXρ gradYρ : Fin d → ℝ)
    (jacXu jacYu : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.of (firstOrderStressTensor d R T eps tauHat alpha ρ u dtρ dtu
        gradXρ gradYρ jacXu jacYu) =
      firstOrderStressTensorMicro d R T eps tauHat ρ u gradYρ jacYu +
        firstOrderStressTensorMacro d R T eps tauHat alpha ρ u dtρ gradXρ jacXu := by
  ext i j
  rw [Matrix.of_apply, firstOrderStressTensor_eq_tilde_sum hR hT,
    ceMomentTildeA1_eq hR hT hρ, ceMomentTildeA2_eq_simplified hR hT,
    ceMomentTildeA3_eq hR hT hρ, ceMomentTildeA4_eq hR hT hρ]
  have hX2 : (∑ l : Fin d, ∑ m : Fin d,
      jacXu m l * ((if i = j then 1 else 0) * (if m = l then 1 else 0) +
        (if i = m then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = m then 1 else 0))) * (ρ * R * T) =
      (ρ * R * T) * (jacXu i j + jacXu j i + (if i = j then 1 else 0) * jacXu.trace) := by
    rw [← ceMomentTildeA2_eq hR hT ρ u jacXu i j, ceMomentTildeA2_eq_simplified hR hT ρ u jacXu i j]
  rw [hX2, sum_grad_mul_eq_rho_mul_sum_div hρ u gradYρ,
    sum_grad_mul_eq_rho_mul_sum_div hρ u gradXρ]
  simp only [firstOrderStressTensorMicro_def, firstOrderStressTensorMacro_def,
    Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  ring

end ChapmanEnskogMoments

/-! ### 5. Non-vacuity intended-domain witnesses in `d = 2` -/

section Witnesses

/-- Non-vacuity witness for `leadingStressTensor`: at `d = 2`, `R = 1`, `T = 1`, `ρ = 2`,
`u = ![1, 0]`, the leading stress tensor equals `2 • 1` and has `(0, 0)` entry `2 ≠ 0`. -/
theorem witness_leadingStressTensor_dim2 :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    Matrix.of (leadingStressTensor 2 1 1 2 u) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      leadingStressTensor 2 1 1 2 u 0 0 = 2 := by
  intro u
  have hm := leadingStressTensor_matrix_eq (d := 2) zero_lt_one zero_lt_one (2 : ℝ) u
  have h00 := leadingStressTensor_eq (d := 2) zero_lt_one zero_lt_one (2 : ℝ) u 0 0
  norm_num at hm h00
  exact ⟨hm, h00⟩

/-- Non-vacuity witness for `firstOrderStressTensor`: at `d = 2`, `R = 1`, `T = 1`, `ρ = 2`,
`u = ![1, 0]`, `\mathcal{T}^{(1)}` matches `\mathcal{T}^{(1,1)} + \mathcal{T}^{(1,2)}` and
has non-zero diagonal and off-diagonal shear entries `(-21, -8, -25)`. -/
theorem witness_firstOrderStressTensor_dim2 :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let dtu : Fin 2 → ℝ := ![0, 0]
    let gradXρ : Fin 2 → ℝ := ![1, 0]
    let gradYρ : Fin 2 → ℝ := ![1, 2]
    let jacXu : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    let jacYu : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 3], ![1, 2]]
    Matrix.of (firstOrderStressTensor 2 1 1 1 1 1 2 u 1 dtu gradXρ gradYρ jacXu jacYu) =
        firstOrderStressTensorMicro 2 1 1 1 1 2 u gradYρ jacYu +
          firstOrderStressTensorMacro 2 1 1 1 1 1 2 u 1 gradXρ jacXu ∧
      firstOrderStressTensor 2 1 1 1 1 1 2 u 1 dtu gradXρ gradYρ jacXu jacYu 0 0 = -21 ∧
      firstOrderStressTensor 2 1 1 1 1 1 2 u 1 dtu gradXρ gradYρ jacXu jacYu 0 1 = -8 ∧
      firstOrderStressTensor 2 1 1 1 1 1 2 u 1 dtu gradXρ gradYρ jacXu jacYu 1 1 = -25 := by
  intro u dtu gradXρ gradYρ jacXu jacYu
  have hm := firstOrderStressTensor_matrix_eq (d := 2) zero_lt_one zero_lt_one
    (by norm_num : (2 : ℝ) ≠ 0) 1 1 1 u 1 dtu gradXρ gradYρ jacXu jacYu
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hm
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hm
  simp only [Matrix.of_apply, firstOrderStressTensorMicro_def, firstOrderStressTensorMacro_def,
    Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply,
    Matrix.trace, Matrix.diag, Fin.sum_univ_two, smul_eq_mul, u, gradXρ, gradYρ, jacXu, jacYu]
    at h00 h01 h11
  norm_num [WithLp.ofLp_toLp] at h00 h01 h11
  exact ⟨hm, h00, h01, h11⟩

/-- Non-vacuity witness for dominated differentiation under `∫_v`: for the explicit `C¹`
trajectory `ρ(t) = 2 + t`, `u(t) = ![1 + t, 0]` in `d = 2`, the time derivative of the centered
`0, 0`-moment integral at `t₀ = 0` equals `ceMomentTildeA3 = 1 ≠ 0`. -/
theorem witness_dominated_diff_dim2 :
    let ρ_fn : ℝ → ℝ := fun t ↦ 2 + t
    let u_fn : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1 + t, 0]
    HasDerivAt
      (fun t ↦ ∫ v : EuclideanSpace ℝ (Fin 2),
        (v 0 - u_fn 0 0) * (v 0 - u_fn 0 0) * maxwellian 2 1 1 (ρ_fn t) (u_fn t) v) 1 0 := by
  intro ρ_fn u_fn
  have hρ_cd : ContDiffAt ℝ 1 ρ_fn 0 := (contDiff_const.add contDiff_id).contDiffAt
  have hu_cd : ContDiffAt ℝ 1 u_fn 0 := by
    have hcomp : u_fn =
        fun t ↦ WithLp.toLp 2 ![1, 0] + t • WithLp.toLp 2 ![1, 0] := by
      funext t; ext i; fin_cases i <;> simp [u_fn]
    rw [hcomp]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  obtain ⟨hd, hval⟩ := hasDerivAt_integral_centeredSq_mul_maxwellian_eq_tildeA3 (d := 2)
    zero_lt_one zero_lt_one hρ_cd hu_cd (by norm_num : ρ_fn 0 ≠ 0) 0 0
  have hderivρ : deriv ρ_fn 0 = 1 := by
    simp [ρ_fn]
  rw [hval, hderivρ] at hd
  simpa using hd

end Witnesses

end Papers.arxiv_2202_00327

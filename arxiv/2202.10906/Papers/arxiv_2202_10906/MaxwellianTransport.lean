module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.MacroConservation
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Local Maxwellian Transport Derivative, Higher Moments, and Vibrational Taylor Bounds

Formalizes higher-order isotropic Gaussian velocity moments, rotational and vibrational energy
variances, the exact kinetic transport derivative of a local Maxwellian distribution, its
rotational, vibrational, stress, and heat-flux moments, and compact-interval Taylor bounds for
`eVib`, `cvVib`, and `relaxationTempVib` used in the Chapman–Enskog expansion of Mathiaud,
Mieussens, and Pfeiffer (`arXiv:2202.10906v1`).

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  , , .

## Formalization notes

None.
-/

public section
noncomputable section
open MeasureTheory Real Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2202_10906

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev isoG (ρ R Teq : ℝ) (u : Vec3) : Vec3 → ℝ :=
  esbgkGaussianTr ρ u ((R * Teq) • (1 : Mat3))
private abbrev velV (R Teq : ℝ) (u v : Vec3) : Vec3 := (1 / Real.sqrt (R * Teq)) • (v - u)
private lemma velV_apply (R Teq : ℝ) (u v : Vec3) (j : Fin 3) :
    velV R Teq u v j = (1 / Real.sqrt (R * Teq)) * (v j - u j) := by
  simp only [velV, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
private lemma integrable_sum_fin3 {f : Fin 3 → Vec3 → ℝ} (hf : ∀ a, Integrable (f a)) :
    Integrable (fun v ↦ ∑ a : Fin 3, f a v) := by
  simp_rw [Fin.sum_univ_three]; exact ((hf 0).fun_add (hf 1)).fun_add (hf 2)
private lemma integral_sum_fin3 {f : Fin 3 → Vec3 → ℝ} (hf : ∀ a, Integrable (f a)) :
    ∫ v, ∑ a : Fin 3, f a v = ∑ a : Fin 3, ∫ v, f a v := by
  simp_rw [Fin.sum_univ_three]
  rw [integral_add ((hf 0).fun_add (hf 1)) (hf 2), integral_add (hf 0) (hf 1)]

/-! ### 1. 1D and 3D Isotropic Gaussian Moments -/

private def stdGauss1D (x : ℝ) : ℝ := (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * x ^ 2)
private lemma integrable_pow_stdGauss1D (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * stdGauss1D x) := by
  have hpos : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ))).congr_fun
      (fun _ _ ↦ by simp only [Real.rpow_natCast, neg_mul]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Iio (0 : ℝ)) measurableSet_Iio
    rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by ext x; simp] at hmp
    exact (hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mp
      ((hpos.const_mul ((-1 : ℝ) ^ k)).congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_apply]; rw [neg_eq_neg_one_mul, mul_pow, neg_sq]; ring))
  exact ((integrableOn_univ.mp (by rw [← Iic_union_Ioi]; exact hneg.union hpos)).const_mul
    (1 / Real.sqrt (2 * Real.pi))).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [stdGauss1D]; ring)
private lemma integral_odd_stdGauss1D {k : ℕ} (hk : Odd k) :
    ∫ x : ℝ, x ^ k * stdGauss1D x = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ ↦ x ^ k * stdGauss1D x) volume
  rw [show (fun x : ℝ ↦ (-x) ^ k * stdGauss1D (-x)) = fun x : ℝ ↦ -(x ^ k * stdGauss1D x) by
    ext x; simp only [stdGauss1D, neg_sq, hk.neg_pow]; ring, integral_neg] at h; linarith
private lemma integral_even_stdGauss1D (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) * stdGauss1D x =
      (2 : ℝ) ^ k * Real.Gamma ((k : ℝ) + 1 / 2) / Real.sqrt Real.pi := by
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (integrable_pow_stdGauss1D (2 * k))
  rw [compl_Ioi] at hsplit
  have hneg_eq : ∫ x in Iic (0 : ℝ), x ^ (2 * k) * stdGauss1D x =
      ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * stdGauss1D x := by
    rw [integral_Iic_eq_integral_Iio]
    have hpre := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ ↦ x ^ (2 * k) * stdGauss1D x) (Iio 0)
    rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by ext x; simp] at hpre; rw [← hpre]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [stdGauss1D, pow_mul]
  rw [show ∫ x : ℝ, x ^ (2 * k) * stdGauss1D x =
        2 * ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * stdGauss1D x by linarith,
    setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) *
      (x ^ ((2 * k : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ (2 : ℝ)))) (fun x _ ↦ by
        dsimp only [stdGauss1D]
        rw [Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring),
    integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)] : (-1 : ℝ) < ((2 * k : ℕ) : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2),
    show (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by push_cast; ring,
    show -(((2 * k : ℕ) : ℝ) + 1) / 2 = -((k : ℝ) + 1 / 2) by push_cast; ring,
    one_div (2 : ℝ), Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv,
    Real.rpow_add zero_lt_two, Real.rpow_natCast,
    show (2 : ℝ) ^ (2⁻¹ : ℝ) = Real.sqrt 2 by rw [← one_div, Real.sqrt_eq_rpow],
    Real.sqrt_mul zero_le_two]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
private def stdGaussMomNat : ℕ → ℕ
  | 0 => 1 | 2 => 1 | 4 => 3 | 6 => 15 | _ => 0
private lemma integral_pow_stdGauss1D_eq {k : ℕ} (hk : k ≤ 6) :
    ∫ x : ℝ, x ^ k * stdGauss1D x = (stdGaussMomNat k : ℝ) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG : ∀ (m : ℕ), m ≤ 3 → Real.Gamma ((m : ℝ) + 1 / 2) =
      (stdGaussMomNat (2 * m) : ℝ) / (2 : ℝ) ^ m * Real.sqrt Real.pi := by
    intro m hm; rcases m with _ | _ | _ | _ | m
    · simp only [Nat.cast_zero, zero_add, mul_zero, pow_zero, div_one, stdGaussMomNat,
        Nat.cast_one, one_mul, Real.Gamma_one_half_eq]
    · rw [Nat.cast_one, add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      simp [stdGaussMomNat]
    · rw [show ((2 : ℕ) : ℝ) + 1 / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; simp [stdGaussMomNat]; ring
    · rw [show ((3 : ℕ) : ℝ) + 1 / 2 = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (5 / 2 : ℝ) = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; simp [stdGaussMomNat]; ring
    · omega
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [integral_even_stdGauss1D, hG m (by omega)]; field_simp [hpi]
  · rw [integral_odd_stdGauss1D ⟨m, rfl⟩,
      show stdGaussMomNat (2 * m + 1) = 0 by rcases m with _ | _ | _ | m <;> rfl]
    simp
private lemma isoMatrix_posDef {c : ℝ} (hc : 0 < c) : (c • (1 : Mat3)).PosDef :=
  Matrix.PosDef.one.smul hc
private lemma isoMatrix_inv {c : ℝ} (hc : c ≠ 0) : (c • (1 : Mat3))⁻¹ = c⁻¹ • (1 : Mat3) :=
  Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
    mul_inv_cancel₀ hc, one_smul])

private lemma toEuclideanLin_smul_one (c : ℝ) (w : Vec3) :
    (c • (1 : Mat3)).toEuclideanLin w = c • w := by
  rw [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_one, LinearMap.id_apply]

private lemma sqrt_cube_nonneg {a : ℝ} (ha : 0 ≤ a) : Real.sqrt (a ^ 3) = Real.sqrt a ^ 3 := by
  rw [pow_three, Real.sqrt_mul ha, Real.sqrt_mul ha]; ring

private lemma esbgkGaussianTr_iso_eq {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq) (u v : Vec3) :
    isoG ρ R Teq u v = (ρ / Real.sqrt (R * Teq) ^ 3) *
      (stdGauss1D (velV R Teq u v 0) * stdGauss1D (velV R Teq u v 1) *
        stdGauss1D (velV R Teq u v 2)) := by
  have hRT : 0 < R * Teq := mul_pos hR hTeq
  rw [isoG, esbgkGaussianTr_eq_formula ρ u (isoMatrix_posDef hRT) v, isoMatrix_inv hRT.ne',
    toEuclideanLin_smul_one, inner_smul_right, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, velV_apply]
  set σ := Real.sqrt (R * Teq); have hσ : 0 < σ := Real.sqrt_pos.mpr hRT
  rw [show (((2 * Real.pi) • ((R * Teq) • (1 : Mat3))).det) = ((2 * Real.pi) * (R * Teq)) ^ 3 by
      rw [smul_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin],
    show Real.sqrt (((2 * Real.pi) * (R * Teq)) ^ 3) = Real.sqrt (2 * Real.pi) ^ 3 * σ ^ 3 by
      rw [sqrt_cube_nonneg (by positivity), Real.sqrt_mul (by positivity), mul_pow],
    show (R * Teq)⁻¹ = (1 / σ) ^ 2 by rw [one_div, inv_pow, Real.sq_sqrt hRT.le],
    show -(1 / 2) * ((1 / σ) ^ 2 * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 + (v 2 - u 2) ^ 2)) =
      -(1 / 2) * ((1 / σ) * (v 0 - u 0)) ^ 2 +
        (-(1 / 2) * ((1 / σ) * (v 1 - u 1)) ^ 2 + -(1 / 2) * ((1 / σ) * (v 2 - u 2)) ^ 2) by ring,
    Real.exp_add, Real.exp_add]
  simp only [stdGauss1D]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne', hσ.ne']

private lemma integral_vec3_prod (h₀ h₁ h₂ : ℝ → ℝ) :
    ∫ w : Vec3, h₀ (w 0) * h₁ (w 1) * h₂ (w 2) =
      (∫ x : ℝ, h₀ x) * (∫ x : ℝ, h₁ x) * (∫ x : ℝ, h₂ x) := by
  have mp3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have mp2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have mp1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  have mp0 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  rw [show ∫ w : Vec3, h₀ (w 0) * h₁ (w 1) * h₂ (w 2) =
        ∫ x : Fin 3 → ℝ, h₀ (x 0) * (h₁ (x 1) * h₂ (x 2)) by
      rw [← mp3.integral_comp']; congr 1; ext x; simp [mul_assoc],
    show ∫ x : Fin 3 → ℝ, h₀ (x 0) * (h₁ (x 1) * h₂ (x 2)) =
        ∫ p : ℝ × (Fin 2 → ℝ), h₀ p.1 * (h₁ (p.2 0) * h₂ (p.2 1)) by rw [← mp2.integral_comp']; rfl,
    Measure.volume_eq_prod, integral_prod_mul h₀ (fun y : Fin 2 → ℝ ↦ h₁ (y 0) * h₂ (y 1)),
    show ∫ y : Fin 2 → ℝ, h₁ (y 0) * h₂ (y 1) = ∫ p : ℝ × (Fin 1 → ℝ), h₁ p.1 * h₂ (p.2 0) by
      rw [← mp1.integral_comp']; rfl,
    Measure.volume_eq_prod, integral_prod_mul h₁ (fun z : Fin 1 → ℝ ↦ h₂ (z 0)),
    show ∫ z : Fin 1 → ℝ, h₂ (z 0) = ∫ x : ℝ, h₂ x by rw [← mp0.integral_comp']; congr 1,
    mul_assoc]

private lemma integrable_vec3_prod {h₀ h₁ h₂ : ℝ → ℝ}
    (i₀ : Integrable h₀) (i₁ : Integrable h₁) (i₂ : Integrable h₂) :
    Integrable (fun w : Vec3 ↦ h₀ (w 0) * h₁ (w 1) * h₂ (w 2)) := by
  have j2 := ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr i₂
  have j12 : Integrable (fun y : Fin 2 → ℝ ↦ h₁ (y 0) * h₂ (y 1)) :=
    (((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).measurableEmbedding).mpr
      (i₁.mul_prod j2)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have j012 : Integrable (fun x : Fin 3 → ℝ ↦ h₀ (x 0) * (h₁ (x 1) * h₂ (x 2))) :=
    (((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).measurableEmbedding).mpr
      (i₀.mul_prod j12)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).mpr j012).congr
    (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

private lemma integral_isoGaussian_monomial {k₀ k₁ k₂ : ℕ}
    (h0 : k₀ ≤ 6) (h1 : k₁ ≤ 6) (h2 : k₂ ≤ 6)
    {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq) (u : Vec3) :
    ∫ v : Vec3, velV R Teq u v 0 ^ k₀ * velV R Teq u v 1 ^ k₁ * velV R Teq u v 2 ^ k₂ *
      isoG ρ R Teq u v =
      ρ * (stdGaussMomNat k₀ * stdGaussMomNat k₁ * stdGaussMomNat k₂ : ℕ) := by
  set σ := Real.sqrt (R * Teq); have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hR hTeq)
  let G : Vec3 → ℝ := fun w ↦
    (w 0 ^ k₀ * stdGauss1D (w 0)) * (w 1 ^ k₁ * stdGauss1D (w 1)) * (w 2 ^ k₂ * stdGauss1D (w 2))
  rw [show (fun v : Vec3 ↦ velV R Teq u v 0 ^ k₀ * velV R Teq u v 1 ^ k₁ *
        velV R Teq u v 2 ^ k₂ * isoG ρ R Teq u v) =
      fun v : Vec3 ↦ (ρ / σ ^ 3) * G ((1 / σ) • (v - u)) by
      ext v; rw [esbgkGaussianTr_iso_eq hR hTeq u v]; dsimp only [G, velV]; ring,
    integral_const_mul, ← integral_add_right_eq_self (fun v : Vec3 ↦ G ((1 / σ) • (v - u))) u]
  simp_rw [add_sub_cancel_right]
  rw [Measure.integral_comp_smul_of_nonneg G (1 / σ) (hR := by positivity) (μ := volume),
    finrank_euclideanSpace_fin, smul_eq_mul,
    show ∫ w : Vec3, G w = (∫ x : ℝ, x ^ k₀ * stdGauss1D x) * (∫ x : ℝ, x ^ k₁ * stdGauss1D x) *
      (∫ x : ℝ, x ^ k₂ * stdGauss1D x) from integral_vec3_prod (fun x ↦ x ^ k₀ * stdGauss1D x)
        (fun x ↦ x ^ k₁ * stdGauss1D x) (fun x ↦ x ^ k₂ * stdGauss1D x),
    integral_pow_stdGauss1D_eq h0, integral_pow_stdGauss1D_eq h1, integral_pow_stdGauss1D_eq h2]
  push_cast; field_simp [hσ.ne']

private lemma integrable_isoGaussian_monomial (k₀ k₁ k₂ : ℕ) {ρ R Teq : ℝ}
    (hR : 0 < R) (hTeq : 0 < Teq) (u : Vec3) :
    Integrable (fun v : Vec3 ↦ velV R Teq u v 0 ^ k₀ * velV R Teq u v 1 ^ k₁ *
      velV R Teq u v 2 ^ k₂ * isoG ρ R Teq u v) := by
  set σ := Real.sqrt (R * Teq); have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hR hTeq)
  exact ((((integrable_vec3_prod (integrable_pow_stdGauss1D k₀) (integrable_pow_stdGauss1D k₁)
      (integrable_pow_stdGauss1D k₂)).comp_smul (by positivity : (1 / σ : ℝ) ≠ 0)).comp_sub_right
      u).const_mul (ρ / σ ^ 3)).congr (Filter.Eventually.of_forall fun v ↦ by
    dsimp only [Function.comp_apply]; rw [esbgkGaussianTr_iso_eq hR hTeq u v]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma norm_V_sq_eq (R Teq : ℝ) (u v : Vec3) :
    ‖velV R Teq u v‖ ^ 2 = velV R Teq u v 0 ^ 2 + velV R Teq u v 1 ^ 2 + velV R Teq u v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma integrable_V_pow_norm_sq {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq) (u : Vec3) :
    ∀ (m k₀ k₁ k₂ : ℕ), Integrable (fun v : Vec3 ↦ velV R Teq u v 0 ^ k₀ * velV R Teq u v 1 ^ k₁ *
      velV R Teq u v 2 ^ k₂ * ‖velV R Teq u v‖ ^ (2 * m) * isoG ρ R Teq u v)
  | 0, k₀, k₁, k₂ => by simpa only [mul_zero, pow_zero, mul_one] using
      integrable_isoGaussian_monomial k₀ k₁ k₂ hR hTeq u
  | m + 1, k₀, k₁, k₂ => by
    refine (((integrable_V_pow_norm_sq (ρ := ρ) hR hTeq u m (k₀ + 2) k₁ k₂).fun_add
      (integrable_V_pow_norm_sq (ρ := ρ) hR hTeq u m k₀ (k₁ + 2) k₂)).fun_add
      (integrable_V_pow_norm_sq (ρ := ρ) hR hTeq u m k₀ k₁ (k₂ + 2))).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, pow_add, pow_add, pow_add,
      norm_V_sq_eq]; ring

private lemma coord_eq_monomial (w : Vec3) (a : Fin 3) :
    w a = w 0 ^ (if a = 0 then 1 else 0) * w 1 ^ (if a = 1 then 1 else 0) *
      w 2 ^ (if a = 2 then 1 else 0) := by fin_cases a <;> simp

private lemma coord_sq_eq_monomial (w : Vec3) (a : Fin 3) :
    w a ^ 2 = w 0 ^ (if a = 0 then 2 else 0) * w 1 ^ (if a = 1 then 2 else 0) *
      w 2 ^ (if a = 2 then 2 else 0) := by fin_cases a <;> simp

/-- Any velocity moment of `esbgkGaussianTr` with an odd integrand around the bulk velocity `u`
vanishes identically. -/
theorem integral_isoGaussian_odd_zero (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (Pi : Matrix (Fin 3) (Fin 3) ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hodd : ∀ v, φ ((2 : ℝ) • u - v) = -φ v) :
    ∫ v, φ v * esbgkGaussianTr ρ u Pi v = 0 := by
  have h := integral_sub_left_eq_self (fun v : Vec3 ↦ φ v * esbgkGaussianTr ρ u Pi v)
    (μ := volume) ((2 : ℝ) • u)
  have hsym : ∀ v : Vec3, esbgkGaussianTr ρ u Pi ((2 : ℝ) • u - v) = esbgkGaussianTr ρ u Pi v :=
    fun v ↦ by
      simp only [esbgkGaussianTr_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
      rw [show (2 : ℝ) • u - v - u = -(v - u) by
        ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring,
        map_neg, inner_neg_neg]
  rw [show (fun v : Vec3 ↦ φ ((2 : ℝ) • u - v) * esbgkGaussianTr ρ u Pi ((2 : ℝ) • u - v)) =
      fun v : Vec3 ↦ -(φ v * esbgkGaussianTr ρ u Pi v) by ext v; rw [hodd v, hsym v]; ring,
    integral_neg] at h; linarith

private abbrev e3 (a j : Fin 3) : ℕ := if a = j then 1 else 0

private lemma stdGaussMomNat_pair_sixth (a b : Fin 3) :
    (∑ c : Fin 3, ∑ d : Fin 3,
      stdGaussMomNat (e3 a 0 + e3 b 0 + 2 * e3 c 0 + 2 * e3 d 0) *
      stdGaussMomNat (e3 a 1 + e3 b 1 + 2 * e3 c 1 + 2 * e3 d 1) *
      stdGaussMomNat (e3 a 2 + e3 b 2 + 2 * e3 c 2 + 2 * e3 d 2)) = if a = b then 35 else 0 := by
  decide +revert

private lemma stdGaussMomNat_fourth (a b c d : Fin 3) :
    stdGaussMomNat (e3 a 0 + e3 b 0 + e3 c 0 + e3 d 0) *
      stdGaussMomNat (e3 a 1 + e3 b 1 + e3 c 1 + e3 d 1) *
      stdGaussMomNat (e3 a 2 + e3 b 2 + e3 c 2 + e3 d 2) =
      e3 a b * e3 c d + e3 a c * e3 b d + e3 a d * e3 b c := by
  decide +revert

private lemma integral_isoGaussian_V_pair_norm_fourth {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq)
    (u : Vec3) (a b : Fin 3) :
    ∫ v, ((1 / Real.sqrt (R * Teq)) * (v a - u a)) * ((1 / Real.sqrt (R * Teq)) * (v b - u b)) *
        ‖(1 / Real.sqrt (R * Teq)) • (v - u)‖ ^ 4 * esbgkGaussianTr ρ u ((R * Teq) • (1 : Mat3)) v =
      if a = b then 35 * ρ else 0 := by
  let V := velV R Teq u; let G := isoG ρ R Teq u
  let T : Fin 3 → Fin 3 → Vec3 → ℝ := fun c d v ↦ V v a * V v b * V v c ^ 2 * V v d ^ 2 * G v
  let k : Fin 3 → Fin 3 → Fin 3 → ℕ := fun c d j ↦ e3 a j + e3 b j + 2 * e3 c j + 2 * e3 d j
  have hmono : ∀ c d v, T c d v =
      V v 0 ^ k c d 0 * V v 1 ^ k c d 1 * V v 2 ^ k c d 2 * G v := fun c d v ↦ by
    dsimp only [T]; rw [coord_eq_monomial _ a, coord_eq_monomial _ b, coord_sq_eq_monomial _ c,
      coord_sq_eq_monomial _ d]; simp only [k, e3, pow_add, mul_ite, mul_one, mul_zero]; ring
  have hint : ∀ c d : Fin 3, Integrable (T c d) := fun c d ↦ by
    rw [show T c d = _ from funext (hmono c d)]
    exact integrable_isoGaussian_monomial _ _ _ hR hTeq u
  have hval : ∀ c d : Fin 3, ∫ v : Vec3, T c d v = ρ *
      ((stdGaussMomNat (k c d 0) * stdGaussMomNat (k c d 1) * stdGaussMomNat (k c d 2) : ℕ) : ℝ) :=
    fun c d ↦ by
      rw [show T c d = _ from funext (hmono c d)]
      exact integral_isoGaussian_monomial (by dsimp [k, e3]; split_ifs <;> omega)
        (by dsimp [k, e3]; split_ifs <;> omega) (by dsimp [k, e3]; split_ifs <;> omega) hR hTeq u
  rw [show (fun v : Vec3 ↦ ((1 / Real.sqrt (R * Teq)) * (v a - u a)) *
        ((1 / Real.sqrt (R * Teq)) * (v b - u b)) *
        ‖(1 / Real.sqrt (R * Teq)) • (v - u)‖ ^ 4 * G v) =
      fun v : Vec3 ↦ ∑ c : Fin 3, ∑ d : Fin 3, T c d v by
      ext v; simp only [T, V, velV_apply, Fin.sum_univ_three]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, show ‖(1 / Real.sqrt (R * Teq)) • (v - u)‖ ^ 2 =
        ‖velV R Teq u v‖ ^ 2 from rfl, norm_V_sq_eq]; simp only [velV_apply]; ring,
    integral_sum_fin3 fun c ↦ integrable_sum_fin3 (hint c)]
  simp_rw [fun c ↦ integral_sum_fin3 (hint c), hval, ← Finset.mul_sum, ← Nat.cast_sum]
  dsimp only [k]; rw [stdGaussMomNat_pair_sixth a b]; split_ifs <;> push_cast <;> ring

/-- Sixth-order isotropic Gaussian moment `∫ V_a^2 ‖V‖^4 𝒢_{tr}(v) dv = 35 ρ`. -/
theorem integral_isoGaussian_V_sq_norm_fourth {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq)
    (u : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    ∫ v, ((1 / Real.sqrt (R * Teq)) * (v a - u a)) ^ 2 *
        ‖(1 / Real.sqrt (R * Teq)) • (v - u)‖ ^ 4 *
        esbgkGaussianTr ρ u ((R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v = 35 * ρ := by
  simpa [sq] using integral_isoGaussian_V_pair_norm_fourth hR hTeq u a a

/-- Off-diagonal sixth-order isotropic Gaussian moment
`∫ V_a V_b ‖V‖^4 𝒢_{tr}(v) dv = 0` for `a ≠ b`. -/
theorem integral_isoGaussian_V_cross_norm_fourth {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq)
    (u : EuclideanSpace ℝ (Fin 3)) {a b : Fin 3} (hab : a ≠ b) :
    ∫ v, ((1 / Real.sqrt (R * Teq)) * (v a - u a)) * ((1 / Real.sqrt (R * Teq)) * (v b - u b)) *
        ‖(1 / Real.sqrt (R * Teq)) • (v - u)‖ ^ 4 *
        esbgkGaussianTr ρ u ((R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v = 0 := by
  simpa [hab] using integral_isoGaussian_V_pair_norm_fourth hR hTeq u a b

/-- Fourth-order isotropic Gaussian tensor moment
`∫ V_a V_b V_c V_d 𝒢_{tr}(v) dv = ρ (δ_{ab} δ_{cd} + δ_{ac} δ_{bd} + δ_{ad} δ_{bc})`. -/
theorem integral_isoGaussian_V_fourth {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq)
    (u : EuclideanSpace ℝ (Fin 3)) (a b c d : Fin 3) :
    ∫ v, ((1 / Real.sqrt (R * Teq)) * (v a - u a)) * ((1 / Real.sqrt (R * Teq)) * (v b - u b)) *
        ((1 / Real.sqrt (R * Teq)) * (v c - u c)) * ((1 / Real.sqrt (R * Teq)) * (v d - u d)) *
        esbgkGaussianTr ρ u ((R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v =
      ρ * ((if a = b then 1 else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
        (if a = d then 1 else 0) * (if b = c then 1 else 0)) := by
  let k : Fin 3 → ℕ := fun j ↦ e3 a j + e3 b j + e3 c j + e3 d j
  rw [show (fun v : Vec3 ↦ ((1 / Real.sqrt (R * Teq)) * (v a - u a)) *
        ((1 / Real.sqrt (R * Teq)) * (v b - u b)) * ((1 / Real.sqrt (R * Teq)) * (v c - u c)) *
        ((1 / Real.sqrt (R * Teq)) * (v d - u d)) * isoG ρ R Teq u v) =
      fun v : Vec3 ↦ velV R Teq u v 0 ^ k 0 * velV R Teq u v 1 ^ k 1 * velV R Teq u v 2 ^ k 2 *
        isoG ρ R Teq u v by
      ext v; simp_rw [← velV_apply]
      rw [coord_eq_monomial _ a, coord_eq_monomial _ b, coord_eq_monomial _ c,
        coord_eq_monomial _ d]; simp only [k, e3, pow_add]; ring,
    integral_isoGaussian_monomial (by dsimp [k, e3]; split_ifs <;> omega)
      (by dsimp [k, e3]; split_ifs <;> omega) (by dsimp [k, e3]; split_ifs <;> omega) hR hTeq u]
  simpa only [k, e3, Nat.cast_add, Nat.cast_mul, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
    using congrArg (fun n : ℕ ↦ ρ * (n : ℝ)) (stdGaussMomNat_fourth a b c d)

/-- Fourth-order isotropic Gaussian moment `∫ V_a V_b ‖V‖^2 𝒢_{tr}(v) dv = 5 ρ δ_{ab}`. -/
theorem integral_isoGaussian_V_outer_norm_sq {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq)
    (u : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    ∫ v, ((1 / Real.sqrt (R * Teq)) * (v a - u a)) * ((1 / Real.sqrt (R * Teq)) * (v b - u b)) *
        ‖(1 / Real.sqrt (R * Teq)) • (v - u)‖ ^ 2 *
        esbgkGaussianTr ρ u ((R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v =
      if a = b then 5 * ρ else 0 := by
  let V := velV R Teq u; let G := isoG ρ R Teq u
  let T : Fin 3 → Vec3 → ℝ := fun c v ↦ V v a * V v b * V v c * V v c * G v
  have hint : ∀ c : Fin 3, Integrable (T c) := fun c ↦ by
    let k : Fin 3 → ℕ := fun j ↦ e3 a j + e3 b j + 2 * e3 c j
    exact (integrable_isoGaussian_monomial (k 0) (k 1) (k 2) hR hTeq u).congr
      (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [T, V, G]; rw [show velV R Teq u v a * velV R Teq u v b * velV R Teq u v c *
          velV R Teq u v c = velV R Teq u v a * velV R Teq u v b * velV R Teq u v c ^ 2 by ring,
          coord_eq_monomial _ a, coord_eq_monomial _ b, coord_sq_eq_monomial _ c]
        simp only [k, e3, pow_add, mul_ite, mul_one, mul_zero]; ring)
  rw [show (fun v : Vec3 ↦ ((1 / Real.sqrt (R * Teq)) * (v a - u a)) *
        ((1 / Real.sqrt (R * Teq)) * (v b - u b)) *
        ‖(1 / Real.sqrt (R * Teq)) • (v - u)‖ ^ 2 * G v) = fun v : Vec3 ↦ ∑ c : Fin 3, T c v by
      ext v; simp only [T, V, Fin.sum_univ_three, ← velV_apply]
      rw [show ‖(1 / Real.sqrt (R * Teq)) • (v - u)‖ ^ 2 = ‖velV R Teq u v‖ ^ 2 from rfl,
        norm_V_sq_eq]; ring, integral_sum_fin3 hint]
  simp only [T, V, G, isoG, velV_apply]; simp_rw [integral_isoGaussian_V_fourth hR hTeq u a b _ _]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three] <;> ring

/-! ### 2. Rotational and Vibrational Second Moments -/

private lemma integrableOn_pow_esbgkGaussianRot {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T)
    (k : ℕ) : IntegrableOn (fun ε : ℝ ↦ ε ^ k * esbgkGaussianRot δ R T ε) (Ioi 0) := by
  have hs : (-1 : ℝ) < (δ - 2) / 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hscaled : Integrable (fun ε : ℝ ↦ ((1 / Real.Gamma (δ / 2)) / (R * T) ^ (δ / 2)) *
      (ε ^ ((δ - 2) / 2 + (k : ℝ)) * Real.exp (-(R * T)⁻¹ * ε ^ (1 : ℝ))))
      (volume.restrict (Ioi 0)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one
      (inv_pos.mpr (mul_pos hR hT))).const_mul _
  refine hscaled.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun ε hε ↦ ?_)
  have hε_pos : 0 < ε := hε
  dsimp only; rw [esbgkGaussianRot_of_pos hε_pos, Real.rpow_one, Real.rpow_add hε_pos,
    Real.rpow_natCast, show -(R * T)⁻¹ * ε = -ε / (R * T) by ring]; ring

/-- Second moment of the rotational Gamma distribution:
`∫_{ε > 0} ε² 𝒢_{rot}[T](ε) dε = (δ / 2)(δ / 2 + 1)(R T)²`. -/
theorem integral_sq_esbgkGaussianRot {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T) :
    ∫ ε in Ioi (0 : ℝ), ε ^ 2 * esbgkGaussianRot δ R T ε =
      (δ / 2) * (δ / 2 + 1) * (R * T) ^ 2 := by
  have hcongr : EqOn (fun ε ↦ ε ^ 2 * esbgkGaussianRot δ R T ε)
      (fun ε ↦ ((1 / Real.Gamma (δ / 2)) / (R * T) ^ (δ / 2)) *
        (ε ^ (δ / 2 + 2 - 1) * Real.exp (-((R * T)⁻¹ * ε)))) (Ioi 0) := fun ε hε ↦ by
    have hε' : 0 < ε := hε
    have hε2 : ε ^ 2 * ε ^ ((δ - 2) / 2) = ε ^ (δ / 2 + 2 - 1) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε']; congr 1; push_cast; ring
    dsimp only; rw [esbgkGaussianRot_of_pos hε', show -ε / (R * T) = -((R * T)⁻¹ * ε) by ring,
      ← hε2]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (inv_pos.mpr (mul_pos hR hT)),
    one_div (R * T)⁻¹, inv_inv, show δ / 2 + 2 = (δ / 2 + 1) + 1 by ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one (half_pos hδ).ne',
    Real.rpow_add (mul_pos hR hT), Real.rpow_add (mul_pos hR hT), Real.rpow_one]
  field_simp [(Real.Gamma_pos_of_pos (half_pos hδ)).ne',
    (Real.rpow_pos_of_pos (mul_pos hR hT) _).ne']

/-- Variance of the rotational energy under `𝒢_{rot}[T]`:
`∫_{ε > 0} (ε - e_{rot}(T))² 𝒢_{rot}[T](ε) dε = (δ / 2)(R T)²`. -/
theorem rot_energy_variance {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T) :
    ∫ ε in Ioi (0 : ℝ), (ε - eRot δ R T) ^ 2 * esbgkGaussianRot δ R T ε =
      (δ / 2) * (R * T) ^ 2 := by
  have h0 : IntegrableOn (fun ε ↦ eRot δ R T ^ 2 * esbgkGaussianRot δ R T ε) (Ioi 0) :=
    ((integrableOn_pow_esbgkGaussianRot hδ hR hT 0).const_mul (eRot δ R T ^ 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [pow_zero, one_mul])
  have h1 : IntegrableOn (fun ε ↦ (2 * eRot δ R T) * (ε * esbgkGaussianRot δ R T ε)) (Ioi 0) :=
    ((integrableOn_pow_esbgkGaussianRot hδ hR hT 1).const_mul (2 * eRot δ R T)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [pow_one])
  have h2 := integrableOn_pow_esbgkGaussianRot hδ hR hT 2
  rw [show (fun ε : ℝ ↦ (ε - eRot δ R T) ^ 2 * esbgkGaussianRot δ R T ε) =
      fun ε : ℝ ↦ (ε ^ 2 * esbgkGaussianRot δ R T ε -
        (2 * eRot δ R T) * (ε * esbgkGaussianRot δ R T ε)) +
        eRot δ R T ^ 2 * esbgkGaussianRot δ R T ε by ext ε; ring,
    integral_add (h2.fun_sub h1) h0, integral_sub h2 h1, integral_const_mul, integral_const_mul,
    integral_sq_esbgkGaussianRot hδ hR hT, integral_energy_esbgkGaussianRot hδ hR hT,
    integral_esbgkGaussianRot hδ hR hT, eRot_apply]; ring

private lemma summable_pow_esbgkGaussianVib {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) (k : ℕ) :
    Summable (fun i : ℕ ↦ (i : ℝ) ^ k * esbgkGaussianVib T₀ T i) := by
  have hnorm : ‖Real.exp (-T₀ / T)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hT)
  refine ((summable_pow_mul_geometric_of_norm_lt_one k hnorm).mul_left
    (1 - Real.exp (-T₀ / T))).congr fun i ↦ ?_
  rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul,
    show -(i : ℝ) * (T₀ / T) = (i : ℝ) * (-T₀ / T) by ring]; ring

/-- Second moment of the vibrational geometric distribution:
`∑'_{i=0}^∞ i² 𝒢_{vib}[T₀, T](i) = q (1 + q) / (1 - q)²` where `q = exp(-T₀ / T)`. -/
theorem tsum_sq_esbgkGaussianVib {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    ∑' i : ℕ, (i : ℝ) ^ 2 * esbgkGaussianVib T₀ T i =
      Real.exp (-T₀ / T) * (1 + Real.exp (-T₀ / T)) / (1 - Real.exp (-T₀ / T)) ^ 2 := by
  set q := Real.exp (-T₀ / T)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hT)
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hq1
  have hs0 := summable_geometric_of_norm_lt_one hnorm
  have hs1 : Summable (fun i : ℕ ↦ (i : ℝ) * q ^ i) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs2 := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm; have hshift := hs2.tsum_eq_zero_add
  rw [show (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ 2 * q ^ (i + 1)) =
      fun i : ℕ ↦ q * ((i : ℝ) ^ 2 * q ^ i + 2 * ((i : ℝ) * q ^ i) + q ^ i) by
      ext i; push_cast; rw [pow_succ]; ring,
    tsum_mul_left, (hs2.add (hs1.mul_left 2)).tsum_add hs0, hs2.tsum_add (hs1.mul_left 2),
    tsum_mul_left, (hasSum_geometric_of_norm_lt_one hnorm).tsum_eq,
    tsum_coe_mul_geometric_of_norm_lt_one hnorm] at hshift
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_add] at hshift
  rw [show (fun i : ℕ ↦ (i : ℝ) ^ 2 * esbgkGaussianVib T₀ T i) =
      fun i : ℕ ↦ (1 - q) * ((i : ℝ) ^ 2 * q ^ i) by
      ext i; rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul,
        show -(i : ℝ) * (T₀ / T) = (i : ℝ) * (-T₀ / T) by ring]; ring,
    tsum_mul_left, show (1 - q) * ∑' i : ℕ, (i : ℝ) ^ 2 * q ^ i =
      q * (2 * (q / (1 - q) ^ 2) + (1 - q)⁻¹) by linarith]
  field_simp [(sub_pos.mpr hq1).ne']; ring

/-- Variance of the vibrational energy under `𝒢_{vib}[T₀, T]`:
`∑'_{i=0}^∞ (i R T₀ - e_{vib}(T))² 𝒢_{vib}[T₀, T](i) = R T² c_v^{vib}(T)`. -/
theorem vib_energy_variance {R T₀ T : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) :
    ∑' i : ℕ, ((i : ℝ) * R * T₀ - eVib R T₀ T) ^ 2 * esbgkGaussianVib T₀ T i =
      R * T ^ 2 * cvVib R T₀ T := by
  have hs0 : Summable (fun i : ℕ ↦ esbgkGaussianVib T₀ T i) := by
    simpa only [pow_zero, one_mul] using summable_pow_esbgkGaussianVib hT₀ hT 0
  have hs1 : Summable (fun i : ℕ ↦ (i : ℝ) * R * T₀ * esbgkGaussianVib T₀ T i) :=
    ((summable_pow_esbgkGaussianVib hT₀ hT 1).mul_left (R * T₀)).congr fun _ ↦ by
      simp only [pow_one]; ring
  have hs2 := summable_pow_esbgkGaussianVib hT₀ hT 2
  rw [show (fun i : ℕ ↦ ((i : ℝ) * R * T₀ - eVib R T₀ T) ^ 2 * esbgkGaussianVib T₀ T i) =
      fun i : ℕ ↦ (R * T₀) ^ 2 * ((i : ℝ) ^ 2 * esbgkGaussianVib T₀ T i) -
        (2 * eVib R T₀ T) * ((i : ℝ) * R * T₀ * esbgkGaussianVib T₀ T i) +
        (eVib R T₀ T ^ 2) * esbgkGaussianVib T₀ T i by ext i; ring,
    ((hs2.mul_left _).sub (hs1.mul_left _)).tsum_add (hs0.mul_left _),
    (hs2.mul_left _).tsum_sub (hs1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_sq_esbgkGaussianVib hT₀ hT, tsum_energy_esbgkGaussianVib hT₀ hT,
    tsum_esbgkGaussianVib hT₀ hT, eVib_apply, cvVib_apply]
  set e := Real.exp (T₀ / T); have he : e ≠ 0 := (Real.exp_pos _).ne'
  have he1 : e - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hT))).ne'
  have hq : Real.exp (-T₀ / T) = 1 / e := by
    rw [one_div]; exact eq_inv_of_mul_eq_one_left (by
      dsimp [e]; rw [← Real.exp_add, show -T₀ / T + T₀ / T = 0 by ring, Real.exp_zero])
  rw [hq, show 1 - 1 / e = (e - 1) / e by field_simp [he]]
  field_simp [hR.ne', hT.ne', he, he1]; ring

/-! ### 3. Exact Transport Derivative of a Local Maxwellian -/

/-- Logarithmic transport factor `Φ` satisfying `(∂_t + v · ∇_x) ℳ = ℳ Φ` for a local Maxwellian
`ℳ[ρ, u, T_{eq}]` with Euler-equation residuals `rρ`, `ru`, `rT`. -/
def maxwellianTransportFactor (δ R T₀ ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (Teq : ℝ)
    (gradTeq : EuclideanSpace ℝ (Fin 3)) (gradU : Matrix (Fin 3) (Fin 3) ℝ)
    (rρ : ℝ) (ru : EuclideanSpace ℝ (Fin 3)) (rT : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) : ℝ :=
  let V : EuclideanSpace ℝ (Fin 3) := (1 / Real.sqrt (R * Teq)) • (v - u)
  let J : ℝ := ε / (R * Teq); let K : ℝ := (i : ℝ) * T₀ / Teq
  let divU : ℝ := gradU.trace; let γ : ℝ := adiabaticIndex δ R T₀ Teq
  let Ψ : ℝ := ((1 / 2) * ‖V‖ ^ 2 - 3 / 2) + (J - δ / 2) + (K - vibDof T₀ Teq / 2)
  ((1 / 2) * ‖V‖ ^ 2 - 5 / 2 + (J - δ / 2) + (K - vibDof T₀ Teq / 2)) *
      ⟪V, (R / Real.sqrt (R * Teq)) • gradTeq⟫ +
    (matrixDoubleDot (outerProduct V V - (1 : Matrix (Fin 3) (Fin 3) ℝ)) gradU -
      (γ - 1) * Ψ * divU) +
    (rρ / ρ + ⟪V, ru⟫ / Real.sqrt (R * Teq) + Ψ * (rT / Teq))

@[simp, grind =]
theorem maxwellianTransportFactor_apply (δ R T₀ ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (Teq : ℝ)
    (gradTeq : EuclideanSpace ℝ (Fin 3)) (gradU : Matrix (Fin 3) (Fin 3) ℝ)
    (rρ : ℝ) (ru : EuclideanSpace ℝ (Fin 3)) (rT : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    maxwellianTransportFactor δ R T₀ ρ u Teq gradTeq gradU rρ ru rT v ε i =
      let V : EuclideanSpace ℝ (Fin 3) := (1 / Real.sqrt (R * Teq)) • (v - u)
      let J : ℝ := ε / (R * Teq); let K : ℝ := (i : ℝ) * T₀ / Teq
      let divU : ℝ := gradU.trace; let γ : ℝ := adiabaticIndex δ R T₀ Teq
      let Ψ : ℝ := ((1 / 2) * ‖V‖ ^ 2 - 3 / 2) + (J - δ / 2) + (K - vibDof T₀ Teq / 2)
      ((1 / 2) * ‖V‖ ^ 2 - 5 / 2 + (J - δ / 2) + (K - vibDof T₀ Teq / 2)) *
          ⟪V, (R / Real.sqrt (R * Teq)) • gradTeq⟫ +
        (matrixDoubleDot (outerProduct V V - (1 : Matrix (Fin 3) (Fin 3) ℝ)) gradU -
          (γ - 1) * Ψ * divU) +
        (rρ / ρ + ⟪V, ru⟫ / Real.sqrt (R * Teq) + Ψ * (rT / Teq)) := by rfl

private lemma localMaxwellianParam_explicit {δ R T₀ ρ Teq ε : ℝ}
    (hR : 0 < R) (hTeq : 0 < Teq) (hε : 0 < ε) (u v : Vec3) (i : ℕ) :
    localMaxwellianParam δ R T₀ ρ u Teq v ε i =
      ((1 / Real.sqrt (2 * Real.pi * R) ^ 3) * ((1 / Real.Gamma (δ / 2)) / R ^ (δ / 2)) *
        ε ^ ((δ - 2) / 2)) *
        (ρ * Teq ^ (-(3 + δ) / 2) * (1 - Real.exp (-T₀ / Teq)) *
          Real.exp (-((1 / 2) * ‖v - u‖ ^ 2 + ε) / (R * Teq) - (i : ℝ) * (T₀ / Teq))) := by
  have hRT : 0 < R * Teq := mul_pos hR hTeq
  rw [localMaxwellianParam_apply, esbgkGaussianParam_apply,
    esbgkGaussianTr_eq_formula ρ u (isoMatrix_posDef hRT) v, isoMatrix_inv hRT.ne',
    toEuclideanLin_smul_one, inner_smul_right, real_inner_self_eq_norm_sq,
    esbgkGaussianRot_of_pos hε, esbgkGaussianVib_apply,
    show Real.sqrt (((2 * Real.pi) • ((R * Teq) • (1 : Mat3))).det) =
        Real.sqrt (2 * Real.pi * R) ^ 3 * Teq ^ ((3 : ℝ) / 2) by
      rw [smul_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
        show (2 * Real.pi * (R * Teq)) ^ 3 = (2 * Real.pi * R) ^ 3 * Teq ^ 3 by ring,
        Real.sqrt_mul (by positivity), sqrt_cube_nonneg (by positivity),
        show Real.sqrt (Teq ^ 3) = Teq ^ ((3 : ℝ) / 2) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Teq 3, ← Real.rpow_mul hTeq.le]; norm_num],
    Real.mul_rpow hR.le hTeq.le, show -(3 + δ) / 2 = -((3 : ℝ) / 2) + -(δ / 2) by ring,
    Real.rpow_add hTeq, Real.rpow_neg hTeq.le, Real.rpow_neg hTeq.le,
    show -((1 / 2) * ‖v - u‖ ^ 2 + ε) / (R * Teq) - (i : ℝ) * (T₀ / Teq) =
      (-(1 / 2) * ((R * Teq)⁻¹ * ‖v - u‖ ^ 2) + -ε / (R * Teq)) + -(i : ℝ) * (T₀ / Teq) by ring,
    Real.exp_add, Real.exp_add]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi * R)).ne',
    (Real.rpow_pos_of_pos hTeq _).ne', (Real.rpow_pos_of_pos hR _).ne']

private lemma fderiv_localMaxwellianParam_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {δ R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀)
    {ρ T : E → ℝ} {u : E → Vec3} {p : E} (hρ_pos : 0 < ρ p) (hT_pos : 0 < T p)
    (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p) (hT : DifferentiableAt ℝ T p)
    (v : Vec3) {ε : ℝ} (hε : 0 < ε) (i : ℕ) (w : E) :
    fderiv ℝ (fun y ↦ localMaxwellianParam δ R T₀ (ρ y) (u y) (T y) v ε i) p w =
      localMaxwellianParam δ R T₀ (ρ p) (u p) (T p) v ε i *
        (fderiv ℝ ρ p w / ρ p +
          (∑ b : Fin 3, (v b - u p b) * fderiv ℝ (fun y ↦ u y b) p w) / (R * T p) +
          (((1 / 2) * ‖(1 / Real.sqrt (R * T p)) • (v - u p)‖ ^ 2 - 3 / 2) +
            (ε / (R * T p) - δ / 2) + ((i : ℝ) * T₀ / T p - vibDof T₀ (T p) / 2)) *
            (fderiv ℝ T p w / T p)) := by
  let C : ℝ := (1 / Real.sqrt (2 * Real.pi * R) ^ 3) * ((1 / Real.Gamma (δ / 2)) / R ^ (δ / 2)) *
    ε ^ ((δ - 2) / 2)
  let f2 : E → ℝ := fun y ↦ (T y) ^ (-(3 + δ) / 2)
  let f3 : E → ℝ := fun y ↦ 1 - Real.exp (-T₀ / T y)
  let Efun : E → ℝ := fun y ↦ -((1 / 2) * ‖v - u y‖ ^ 2 + ε) / (R * T y) - (i : ℝ) * (T₀ / T y)
  rw [(Filter.EventuallyEq.fderiv_eq (by
    filter_upwards [hT.continuousAt.eventually (Ioi_mem_nhds hT_pos)] with y hy
    exact localMaxwellianParam_explicit hR hy hε (u y) v i))]
  have hd2 : HasFDerivAt f2 ((f2 p * (-(3 + δ) / 2 / T p)) • fderiv ℝ T p) p :=
    ((Real.hasDerivAt_rpow_const (Or.inl hT_pos.ne')).comp_hasFDerivAt p
      hT.hasFDerivAt).congr_fderiv (by
        ext z; simp only [smul_apply, smul_eq_mul, f2, sub_eq_add_neg, Real.rpow_add hT_pos,
          Real.rpow_neg_one]; ring)
  have hd_invT : HasFDerivAt (fun y ↦ (T y)⁻¹) (-(T p ^ 2)⁻¹ • fderiv ℝ T p) p :=
    (hasDerivAt_inv hT_pos.ne').comp_hasFDerivAt p hT.hasFDerivAt
  have hd3 : HasFDerivAt f3 ((f3 p * (-(vibDof T₀ (T p) / 2) / T p)) • fderiv ℝ T p) p := by
    have hd_negT0 : HasFDerivAt (fun y ↦ -T₀ / T y) ((-T₀ * -(T p ^ 2)⁻¹) • fderiv ℝ T p) p := by
      simpa [div_eq_mul_inv, smul_smul] using hd_invT.const_mul (-T₀)
    refine ((hasFDerivAt_const (1 : ℝ) p).fun_sub
      ((Real.hasDerivAt_exp (-T₀ / T p)).comp_hasFDerivAt p hd_negT0)).congr_fderiv ?_
    ext z; simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul, f3, vibDof_apply]
    rw [show Real.exp (-T₀ / T p) = 1 / Real.exp (T₀ / T p) by
      rw [one_div]; exact eq_inv_of_mul_eq_one_left (by
        rw [← Real.exp_add, show -T₀ / T p + T₀ / T p = 0 by ring, Real.exp_zero])]
    field_simp [hT_pos.ne', (Real.exp_pos _).ne',
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hT_pos))).ne']; ring
  have hd_num : HasFDerivAt (fun y ↦ -((1 / 2) * ‖v - u y‖ ^ 2 + ε))
      ((v 0 - u p 0) • fderiv ℝ (fun y ↦ u y 0) p + (v 1 - u p 1) • fderiv ℝ (fun y ↦ u y 1) p +
        (v 2 - u p 2) • fderiv ℝ (fun y ↦ u y 2) p) p := by
    have hsq : ∀ b : Fin 3, HasFDerivAt (fun y ↦ (v b - u y b) ^ 2)
        (-(2 * (v b - u p b)) • fderiv ℝ (fun y ↦ u y b) p) p := fun b ↦ by
      have hdiff_b : DifferentiableAt ℝ (fun y ↦ u y b) p :=
        ((EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp p hu.hasFDerivAt).differentiableAt
      have hsub : HasFDerivAt (fun y ↦ v b - u y b) (0 - fderiv ℝ (fun y ↦ u y b) p) p :=
        (hasFDerivAt_const (v b) p).fun_sub hdiff_b.hasFDerivAt
      exact ((hsub.fun_mul hsub).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        ring)).congr_fderiv (by ext z; simp [smul_eq_mul]; ring)
    have hnorm : HasFDerivAt (fun y ↦ ‖v - u y‖ ^ 2) _ p :=
      (((hsq 0).fun_add (hsq 1)).fun_add (hsq 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          simp only [PiLp.sub_apply])
    exact (((hnorm.const_mul (1 / 2)).add_const ε).neg).congr_fderiv
      (by ext z; simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]; ring)
  have hd_invRT : HasFDerivAt (fun y ↦ (R * T y)⁻¹) (-(R * T p ^ 2)⁻¹ • fderiv ℝ T p) p :=
    ((hd_invT.const_mul R⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [mul_inv, mul_comm])).congr_fderiv
      (by ext z; simp only [smul_apply, smul_eq_mul]; field_simp [hR.ne', hT_pos.ne'])
  have hd_E : HasFDerivAt Efun _ p :=
    ((hd_num.fun_mul hd_invRT).fun_sub (hd_invT.const_mul ((i : ℝ) * T₀))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Efun, div_eq_mul_inv]; ring)
  have hd4 : HasFDerivAt (fun y ↦ Real.exp (Efun y)) _ p :=
    (Real.hasDerivAt_exp (Efun p)).comp_hasFDerivAt p hd_E
  have htot := (((hρ.hasFDerivAt.fun_mul hd2).fun_mul hd3).fun_mul hd4).const_mul C
  rw [show (fun y ↦ ((1 / Real.sqrt (2 * Real.pi * R) ^ 3) *
        ((1 / Real.Gamma (δ / 2)) / R ^ (δ / 2)) * ε ^ ((δ - 2) / 2)) *
        (ρ y * T y ^ (-(3 + δ) / 2) * (1 - Real.exp (-T₀ / T y)) *
          Real.exp (-((1 / 2) * ‖v - u y‖ ^ 2 + ε) / (R * T y) - (i : ℝ) * (T₀ / T y)))) =
      fun y ↦ C * (ρ y * f2 y * f3 y * Real.exp (Efun y)) from rfl, htot.fderiv,
    show localMaxwellianParam δ R T₀ (ρ p) (u p) (T p) v ε i =
        C * (ρ p * f2 p * f3 p * Real.exp (Efun p)) from
      localMaxwellianParam_explicit hR hT_pos hε (u p) v i]
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, Fin.sum_univ_three]
  rw [show ‖(1 / Real.sqrt (R * T p)) • (v - u p)‖ ^ 2 = ‖v - u p‖ ^ 2 / (R * T p) by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
      Real.sq_sqrt (mul_pos hR hT_pos).le, div_eq_inv_mul]]
  field_simp [hρ_pos.ne', hR.ne', hT_pos.ne']; ring

/-- Exact kinetic transport derivative `(∂_t + v · ∇_x) ℳ = ℳ Φ` of a local Maxwellian
`ℳ[ρ, u, T_{eq}]` (Section 5, `sec: chap` / `sec:NS`). -/
theorem transport_localMaxwellian_eq {δ R T₀ : ℝ}
    (hR : 0 < R) (hT₀ : 0 < T₀)
    {ρ Teq : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin 3)} {ε : ℝ} {i : ℕ}
    (hρ_pos : 0 < ρ t x) (hT_pos : 0 < Teq t x) (hε : 0 < ε)
    (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hT_t : DifferentiableAt ℝ (fun s ↦ Teq s x) t)
    (hρ_x : DifferentiableAt ℝ (ρ t) x)
    (hu_x : DifferentiableAt ℝ (u t) x)
    (hT_x : DifferentiableAt ℝ (Teq t) x) :
    let rρ : ℝ := deriv (fun s ↦ ρ s x) t + ⟪spatialGrad (ρ t) x, u t x⟫ +
      ρ t x * spatialDiv (u t) x
    let ru : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ u s x a) t) +
        matrixMulVec (velGrad (u t) x) (u t x) +
        (ρ t x)⁻¹ • spatialGrad (fun y ↦ ρ t y * R * Teq t y) x
    let rT : ℝ := deriv (fun s ↦ Teq s x) t + ⟪spatialGrad (Teq t) x, u t x⟫ +
      (adiabaticIndex δ R T₀ (Teq t x) - 1) * Teq t x * spatialDiv (u t) x
    deriv (fun s ↦ localMaxwellianParam δ R T₀ (ρ s x) (u s x) (Teq s x) v ε i) t +
      ∑ a : Fin 3, v a *
        fderiv ℝ (fun y ↦ localMaxwellianParam δ R T₀ (ρ t y) (u t y) (Teq t y) v ε i) x
          (EuclideanSpace.single a 1) =
      localMaxwellianParam δ R T₀ (ρ t x) (u t x) (Teq t x) v ε i *
        maxwellianTransportFactor δ R T₀ (ρ t x) (u t x) (Teq t x)
          (spatialGrad (Teq t) x) (velGrad (u t) x) rρ ru rT v ε i := by
  intro rρ ru rT
  have hdt := fderiv_localMaxwellianParam_apply (E := ℝ) (δ := δ) (ρ := fun s ↦ ρ s x)
    (u := fun s ↦ u s x) (T := fun s ↦ Teq s x) hR hT₀ hρ_pos hT_pos hρ_t hu_t hT_t v hε i (1 : ℝ)
  have hdx := fun a : Fin 3 ↦ fderiv_localMaxwellianParam_apply (E := Vec3) (δ := δ) (ρ := ρ t)
    (u := u t) (T := Teq t) hR hT₀ hρ_pos hT_pos hρ_x hu_x hT_x v hε i (EuclideanSpace.single a 1)
  change fderiv ℝ (fun s ↦ localMaxwellianParam δ R T₀ (ρ s x) (u s x) (Teq s x) v ε i) t 1 +
    ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ localMaxwellianParam δ R T₀ (ρ t y) (u t y) (Teq t y)
      v ε i) x (EuclideanSpace.single a 1) = _
  rw [Fin.sum_univ_three, hdt, hdx 0, hdx 1, hdx 2, maxwellianTransportFactor_apply]
  have hp : ∀ a : Fin 3, fderiv ℝ (fun y ↦ ρ t y * R * Teq t y) x (EuclideanSpace.single a 1) =
      R * Teq t x * fderiv ℝ (ρ t) x (EuclideanSpace.single a 1) +
        ρ t x * R * fderiv ℝ (Teq t) x (EuclideanSpace.single a 1) := fun a ↦ by
    rw [fderiv_fun_mul (hρ_x.mul_const R) hT_x, fderiv_mul_const hρ_x R]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  set M := localMaxwellianParam δ R T₀ (ρ t x) (u t x) (Teq t x) v ε i
  set σ := Real.sqrt (R * Teq t x)
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hR hT_pos)).ne'
  have hR_eq : R = σ ^ 2 / Teq t x := by
    rw [show σ ^ 2 = R * Teq t x from Real.sq_sqrt (mul_pos hR hT_pos).le]; field_simp [hT_pos.ne']
  set Ψ : ℝ := ((1 / 2) * ‖(1 / σ) • (v - u t x)‖ ^ 2 - 3 / 2) +
    (ε / (R * Teq t x) - δ / 2) + ((i : ℝ) * T₀ / Teq t x - vibDof T₀ (Teq t x) / 2)
  set Dρt := deriv (fun s ↦ ρ s x) t; set DTt := deriv (fun s ↦ Teq s x) t
  set Dρ : Fin 3 → ℝ := fun a ↦ fderiv ℝ (ρ t) x (EuclideanSpace.single a 1)
  set DT : Fin 3 → ℝ := fun a ↦ fderiv ℝ (Teq t) x (EuclideanSpace.single a 1)
  set Dut : Fin 3 → ℝ := fun b ↦ deriv (fun s ↦ u s x b) t; set γ := adiabaticIndex δ R T₀ (Teq t x)
  set Du : Fin 3 → Fin 3 → ℝ := fun b a ↦ fderiv ℝ (fun y ↦ u t y b) x (EuclideanSpace.single a 1)
  simp only [show ∀ f : ℝ → ℝ, fderiv ℝ f t 1 = deriv f t from fun _ ↦ rfl]
  rw [show M * (Dρt / ρ t x + (∑ b : Fin 3, (v b - u t x b) * Dut b) / (R * Teq t x) +
          Ψ * (DTt / Teq t x)) +
        (v 0 * (M * (Dρ 0 / ρ t x + (∑ b : Fin 3, (v b - u t x b) * Du b 0) / (R * Teq t x) +
            Ψ * (DT 0 / Teq t x))) +
         v 1 * (M * (Dρ 1 / ρ t x + (∑ b : Fin 3, (v b - u t x b) * Du b 1) / (R * Teq t x) +
            Ψ * (DT 1 / Teq t x))) +
         v 2 * (M * (Dρ 2 / ρ t x + (∑ b : Fin 3, (v b - u t x b) * Du b 2) / (R * Teq t x) +
            Ψ * (DT 2 / Teq t x)))) =
      M * ((Dρt + ∑ a : Fin 3, v a * Dρ a) / ρ t x +
        (∑ b : Fin 3, (v b - u t x b) * (Dut b + ∑ a : Fin 3, v a * Du b a)) / (R * Teq t x) +
        Ψ * ((DTt + ∑ a : Fin 3, v a * DT a) / Teq t x)) by simp only [Fin.sum_univ_three]; ring]
  congr 1
  have hAρ : (Dρt + ∑ a : Fin 3, v a * Dρ a) / ρ t x =
      rρ / ρ t x + (∑ a : Fin 3, (v a - u t x a) * Dρ a) / ρ t x - spatialDiv (u t) x := by
    simp only [rρ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      spatialGrad_apply, spatialDiv_apply, Fin.sum_univ_three, Dρ]; field_simp [hρ_pos.ne']; ring
  have hAu : (∑ b : Fin 3, (v b - u t x b) * (Dut b + ∑ a : Fin 3, v a * Du b a)) / (R * Teq t x) =
      ⟪(1 / σ) • (v - u t x), ru⟫ / σ +
        matrixDoubleDot (outerProduct ((1 / σ) • (v - u t x)) ((1 / σ) • (v - u t x)) - 1)
          (velGrad (u t) x) +
        spatialDiv (u t) x - (∑ a : Fin 3, (v a - u t x a) * Dρ a) / ρ t x -
        (∑ a : Fin 3, (v a - u t x a) * DT a) / Teq t x := by
    simp only [ru, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      matrixDoubleDot_apply, outerProduct_apply, matrixMulVec_apply, spatialGrad_apply,
      spatialDiv_apply, velGrad_apply, Matrix.sub_apply, Matrix.one_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.sum_univ_three, hp 0, hp 1, hp 2,
      Dut, Du, Dρ, DT, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    rw [hR_eq]; field_simp [hρ_pos.ne', hT_pos.ne', hσ_ne]; ring
  have hAT : Ψ * ((DTt + ∑ a : Fin 3, v a * DT a) / Teq t x) -
        (∑ a : Fin 3, (v a - u t x a) * DT a) / Teq t x =
      (Ψ - 1) * ⟪(1 / σ) • (v - u t x), (R / σ) • spatialGrad (Teq t) x⟫ -
        (γ - 1) * Ψ * (velGrad (u t) x).trace + Ψ * (rT / Teq t x) := by
    simp only [rT, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      spatialGrad_apply, spatialDiv_apply, velGrad_apply, Matrix.trace, Matrix.diag,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.sum_univ_three, DT, γ]
    rw [hR_eq]; field_simp [hT_pos.ne', hσ_ne]; ring
  rw [show Ψ - 1 = (1 / 2) * ‖(1 / σ) • (v - u t x)‖ ^ 2 - 5 / 2 +
    (ε / (R * Teq t x) - δ / 2) + ((i : ℝ) * T₀ / Teq t x - vibDof T₀ (Teq t x) / 2) by
      dsimp only [Ψ]; ring] at hAT
  dsimp only [Ψ] at hAT ⊢; linarith [hAρ, hAu, hAT]

/-! ### 4. Exact Kinetic Moment Integrals of `ℳ Φ` -/

private lemma kineticIntegral_factor (fv : Vec3 → ℝ) (fε : ℝ → ℝ) (fi : ℕ → ℝ) :
    kineticIntegral (fun v ε i ↦ fv v * fε ε * fi i) =
      (∫ v, fv v) * (∫ ε in Ioi (0 : ℝ), fε ε) * (∑' i, fi i) := by
  rw [kineticIntegral_apply]
  have h1 : ∀ i v, ∫ ε in Ioi (0 : ℝ), fv v * fε ε * fi i =
      (fi i * ∫ ε in Ioi (0 : ℝ), fε ε) * fv v := fun i v ↦ by
    rw [show (fun ε ↦ fv v * fε ε * fi i) = fun ε ↦ (fv v * fi i) * fε ε by ext ε; ring,
      integral_const_mul]; ring
  simp_rw [h1, integral_const_mul, show ∀ i, (fi i * ∫ ε in Ioi (0 : ℝ), fε ε) * ∫ v, fv v =
    ((∫ v, fv v) * ∫ ε in Ioi (0 : ℝ), fε ε) * fi i from fun _ ↦ by ring, tsum_mul_left]

private lemma hasKineticIntegrals_factor {fv : Vec3 → ℝ} {fε : ℝ → ℝ} {fi : ℕ → ℝ}
    (hv : Integrable fv) (hε : IntegrableOn fε (Ioi 0)) (hi : Summable fi) :
    HasKineticIntegrals (fun v ε i ↦ fv v * fε ε * fi i) where
  rot_integrable i v :=
    (hε.const_mul (fv v * fi i)).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
  vel_integrable i := (hv.const_mul (fi i * ∫ ε in Ioi (0 : ℝ), fε ε)).congr
    (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [show (fun ε ↦ fv v * fε ε * fi i) = fun ε ↦ (fv v * fi i) * fε ε by
        ext ε; ring, integral_const_mul]; ring)
  vib_summable := (hi.mul_left ((∫ v, fv v) * ∫ ε in Ioi (0 : ℝ), fε ε)).congr fun i ↦ by
    simp_rw [show ∀ v, ∫ ε in Ioi (0 : ℝ), fv v * fε ε * fi i =
        (fi i * ∫ ε in Ioi (0 : ℝ), fε ε) * fv v from fun v ↦ by
      rw [show (fun ε ↦ fv v * fε ε * fi i) = fun ε ↦ (fv v * fi i) * fε ε by ext ε; ring,
        integral_const_mul]; ring, integral_const_mul]; ring

private lemma rot_centered_integrals {δ R Teq : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hTeq : 0 < Teq) :
    let B : ℝ → ℝ := fun ε ↦ ε / (R * Teq) - δ / 2; let G := esbgkGaussianRot δ R Teq
    IntegrableOn G (Ioi 0) ∧ IntegrableOn (fun ε ↦ ε * G ε) (Ioi 0) ∧
      IntegrableOn (fun ε ↦ B ε * G ε) (Ioi 0) ∧ IntegrableOn (fun ε ↦ ε * (B ε * G ε)) (Ioi 0) ∧
      ∫ ε in Ioi (0 : ℝ), B ε * G ε = 0 ∧
      ∫ ε in Ioi (0 : ℝ), ε * (B ε * G ε) = (δ / 2) * R * Teq := by
  intro B G
  have h0 : IntegrableOn G (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integrableOn_pow_esbgkGaussianRot hδ hR hTeq 0
  have h1 : IntegrableOn (fun ε ↦ ε * G ε) (Ioi 0) := by
    simpa only [pow_one] using integrableOn_pow_esbgkGaussianRot hδ hR hTeq 1
  have h2 := integrableOn_pow_esbgkGaussianRot hδ hR hTeq 2
  refine ⟨h0, h1,
    ((h1.const_mul (R * Teq)⁻¹).sub (h0.const_mul (δ / 2))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, B, G]; ring),
    ((h2.const_mul (R * Teq)⁻¹).sub (h1.const_mul (δ / 2))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, B, G]; ring), ?_, ?_⟩
  · rw [show (fun ε ↦ B ε * G ε) = fun ε ↦ (R * Teq)⁻¹ * (ε * G ε) - (δ / 2) * G ε by
        ext ε; dsimp only [B]; ring, integral_sub (h1.const_mul _) (h0.const_mul _),
      integral_const_mul, integral_const_mul, integral_energy_esbgkGaussianRot hδ hR hTeq,
      integral_esbgkGaussianRot hδ hR hTeq, eRot_apply]; field_simp [hR.ne', hTeq.ne']; ring
  · rw [show (fun ε ↦ ε * (B ε * G ε)) = fun ε ↦ (R * Teq)⁻¹ * (ε ^ 2 * G ε) - (δ / 2) * (ε * G ε)
        by ext ε; dsimp only [B]; ring, integral_sub (h2.const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul, integral_sq_esbgkGaussianRot hδ hR hTeq,
      integral_energy_esbgkGaussianRot hδ hR hTeq, eRot_apply]; field_simp [hR.ne', hTeq.ne']; ring

private lemma vib_centered_tsums {R T₀ Teq : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (hTeq : 0 < Teq) :
    let C : ℕ → ℝ := fun i ↦ (i : ℝ) * T₀ / Teq - vibDof T₀ Teq / 2
    let G := esbgkGaussianVib T₀ Teq
    Summable G ∧ Summable (fun i : ℕ ↦ (i : ℝ) * R * T₀ * G i) ∧
      Summable (fun i : ℕ ↦ C i * G i) ∧ Summable (fun i : ℕ ↦ (i : ℝ) * R * T₀ * (C i * G i)) ∧
      ∑' i : ℕ, C i * G i = 0 ∧
      ∑' i : ℕ, (i : ℝ) * R * T₀ * (C i * G i) = Teq * cvVib R T₀ Teq := by
  intro C G
  have h0 : Summable G := by
    simpa only [pow_zero, one_mul] using summable_pow_esbgkGaussianVib hT₀ hTeq 0
  have h1 : Summable (fun i : ℕ ↦ (i : ℝ) * R * T₀ * G i) :=
    ((summable_pow_esbgkGaussianVib hT₀ hTeq 1).mul_left (R * T₀)).congr fun _ ↦ by
      simp only [pow_one, G]; ring
  have hC : Summable (fun i : ℕ ↦ C i * G i) :=
    ((h1.mul_left (R * Teq)⁻¹).sub (h0.mul_left (vibDof T₀ Teq / 2))).congr fun _ ↦ by
      dsimp only [C, G]; field_simp [hR.ne', hTeq.ne']
  have hiC : Summable (fun i : ℕ ↦ (i : ℝ) * R * T₀ * (C i * G i)) :=
    (((summable_pow_esbgkGaussianVib hT₀ hTeq 2).mul_left (R * T₀ ^ 2 / Teq)).sub
      (h1.mul_left (vibDof T₀ Teq / 2))).congr fun _ ↦ by dsimp only [C, G]; ring
  have hev := eVib_eq_vibDof (R := R) (T₀ := T₀) hTeq.ne'
  have hC0 : ∑' i : ℕ, C i * G i = 0 := by
    rw [show (fun i : ℕ ↦ C i * G i) =
        fun i : ℕ ↦ (R * Teq)⁻¹ * ((i : ℝ) * R * T₀ * G i) - (vibDof T₀ Teq / 2) * G i by
        ext i; dsimp only [C]; field_simp [hR.ne', hTeq.ne'],
      (h1.mul_left _).tsum_sub (h0.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_energy_esbgkGaussianVib hT₀ hTeq, tsum_esbgkGaussianVib hT₀ hTeq, hev]
    field_simp [hR.ne', hTeq.ne']; ring
  refine ⟨h0, h1, hC, hiC, hC0, ?_⟩
  have hvar := vib_energy_variance hR hT₀ hTeq
  rw [show (fun i : ℕ ↦ ((i : ℝ) * R * T₀ - eVib R T₀ Teq) ^ 2 * G i) = fun i : ℕ ↦
        (R * Teq) * ((i : ℝ) * R * T₀ * (C i * G i)) - (eVib R T₀ Teq * R * Teq) * (C i * G i) by
      ext i; dsimp only [C]; rw [hev]; field_simp [hR.ne', hTeq.ne'],
    (hiC.mul_left _).tsum_sub (hC.mul_left _), tsum_mul_left, tsum_mul_left, hC0, mul_zero,
    sub_zero] at hvar
  exact mul_left_cancel₀ (mul_pos hR hTeq).ne' (by linarith)

private def transportPhiV (δ R T₀ ρ : ℝ) (u : Vec3) (Teq : ℝ) (gradTeq : Vec3) (gradU : Mat3)
    (rρ : ℝ) (ru : Vec3) (rT : ℝ) (v : Vec3) : ℝ :=
  let V := velV R Teq u v
  ((1 / 2) * ‖V‖ ^ 2 - 5 / 2) * ⟪V, (R / Real.sqrt (R * Teq)) • gradTeq⟫ +
    matrixDoubleDot (outerProduct V V - 1) gradU +
    (-(adiabaticIndex δ R T₀ Teq - 1) * gradU.trace + rT / Teq) * ((1 / 2) * ‖V‖ ^ 2 - 3 / 2) +
    rρ / ρ + ⟪V, ru⟫ / Real.sqrt (R * Teq)

private def transportL (δ R T₀ : ℝ) (u : Vec3) (Teq : ℝ) (gradTeq : Vec3) (gradU : Mat3)
    (rT : ℝ) (v : Vec3) : ℝ :=
  ⟪velV R Teq u v, (R / Real.sqrt (R * Teq)) • gradTeq⟫ +
    (-(adiabaticIndex δ R T₀ Teq - 1) * gradU.trace + rT / Teq)

private abbrev maxwellianTransportProd (δ R T₀ ρ : ℝ) (u : Vec3) (Teq : ℝ) (gradTeq : Vec3)
    (gradU : Mat3) (rρ : ℝ) (ru : Vec3) (rT : ℝ) (v : Vec3) (ε : ℝ) (i : ℕ) : ℝ :=
  localMaxwellianParam δ R T₀ ρ u Teq v ε i *
    maxwellianTransportFactor δ R T₀ ρ u Teq gradTeq gradU rρ ru rT v ε i

private lemma kineticIntegral_MΦ_triple {δ R T₀ ρ Teq : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT₀ : 0 < T₀) (hTeq : 0 < Teq) (u gradTeq : Vec3) (gradU : Mat3) (rρ : ℝ) (ru : Vec3)
    (rT : ℝ) {wv : Vec3 → ℝ}
    (hIΦ : Integrable (fun v ↦ wv v * (transportPhiV δ R T₀ ρ u Teq gradTeq gradU rρ ru rT v *
      isoG ρ R Teq u v)))
    (hIL : Integrable (fun v ↦ wv v * (transportL δ R T₀ u Teq gradTeq gradU rT v *
      isoG ρ R Teq u v))) :
    let MΦ := maxwellianTransportProd δ R T₀ ρ u Teq gradTeq gradU rρ ru rT
    let IΦ := ∫ v, wv v * (transportPhiV δ R T₀ ρ u Teq gradTeq gradU rρ ru rT v * isoG ρ R Teq u v)
    let IL := ∫ v, wv v * (transportL δ R T₀ u Teq gradTeq gradU rT v * isoG ρ R Teq u v)
    (HasKineticIntegrals (fun v ε i ↦ wv v * MΦ v ε i) ∧
      kineticIntegral (fun v ε i ↦ wv v * MΦ v ε i) = IΦ) ∧
    (HasKineticIntegrals (fun v ε i ↦ wv v * ε * MΦ v ε i) ∧
      kineticIntegral (fun v ε i ↦ wv v * ε * MΦ v ε i) =
        IΦ * eRot δ R Teq + IL * ((δ / 2) * R * Teq)) ∧
    (HasKineticIntegrals (fun v ε i ↦ wv v * ((i : ℝ) * R * T₀) * MΦ v ε i) ∧
      kineticIntegral (fun v ε i ↦ wv v * ((i : ℝ) * R * T₀) * MΦ v ε i) =
        IΦ * eVib R T₀ Teq + IL * (Teq * cvVib R T₀ Teq)) := by
  intro MΦ IΦ IL
  let G := isoG ρ R Teq u; let Gr := esbgkGaussianRot δ R Teq; let Gv := esbgkGaussianVib T₀ Teq
  let B : ℝ → ℝ := fun ε ↦ ε / (R * Teq) - δ / 2
  let C : ℕ → ℝ := fun i ↦ (i : ℝ) * T₀ / Teq - vibDof T₀ Teq / 2
  let Φv := transportPhiV δ R T₀ ρ u Teq gradTeq gradU rρ ru rT
  let L := transportL δ R T₀ u Teq gradTeq gradU rT
  have hgen : ∀ (wε : ℝ → ℝ) (wi : ℕ → ℝ), IntegrableOn (fun ε ↦ wε ε * Gr ε) (Ioi 0) →
      IntegrableOn (fun ε ↦ wε ε * (B ε * Gr ε)) (Ioi 0) →
      Summable (fun i ↦ wi i * Gv i) → Summable (fun i ↦ wi i * (C i * Gv i)) →
      HasKineticIntegrals (fun v ε i ↦ wv v * wε ε * wi i * MΦ v ε i) ∧
      kineticIntegral (fun v ε i ↦ wv v * wε ε * wi i * MΦ v ε i) =
        IΦ * (∫ ε in Ioi (0 : ℝ), wε ε * Gr ε) * (∑' i, wi i * Gv i) +
        IL * (∫ ε in Ioi (0 : ℝ), wε ε * (B ε * Gr ε)) * (∑' i, wi i * Gv i) +
        IL * (∫ ε in Ioi (0 : ℝ), wε ε * Gr ε) * (∑' i, wi i * (C i * Gv i)) := by
    intro wε wi hε0 hεB hi0 hiC
    have hk1 := hasKineticIntegrals_factor hIΦ hε0 hi0
    have hk2 := hasKineticIntegrals_factor hIL hεB hi0
    have hk3 := hasKineticIntegrals_factor hIL hε0 hiC
    rw [show (fun v ε i ↦ wv v * wε ε * wi i * MΦ v ε i) = fun v ε i ↦
        ((wv v * (Φv v * G v)) * (wε ε * Gr ε) * (wi i * Gv i) +
          (wv v * (L v * G v)) * (wε ε * (B ε * Gr ε)) * (wi i * Gv i)) +
          (wv v * (L v * G v)) * (wε ε * Gr ε) * (wi i * (C i * Gv i)) by
        ext v ε i; dsimp only [MΦ, maxwellianTransportProd]
        rw [localMaxwellianParam_apply, esbgkGaussianParam_apply, maxwellianTransportFactor_apply]
        dsimp only [Φv, L, transportPhiV, transportL, velV, G, isoG, Gr, Gv, B, C]; ring]
    exact ⟨(hk1.add hk2).add hk3, by
      rw [kineticIntegral_add (hk1.add hk2) hk3, kineticIntegral_add hk1 hk2,
        kineticIntegral_factor, kineticIntegral_factor, kineticIntegral_factor]⟩
  obtain ⟨hε0, hε1, hB, hεB, hIB, hIεB⟩ := rot_centered_integrals hδ hR hTeq
  obtain ⟨hv0, hv1, hvC, hviC, hIC, hIiC⟩ := vib_centered_tsums hR hT₀ hTeq
  have htr := hgen 1 1 (by simpa only [Pi.one_apply, one_mul] using hε0)
    (by simpa only [Pi.one_apply, one_mul] using hB)
    (by simpa only [Pi.one_apply, one_mul] using hv0)
    (by simpa only [Pi.one_apply, one_mul] using hvC)
  have hrot := hgen id 1 hε1 hεB (by simpa only [Pi.one_apply, one_mul] using hv0)
    (by simpa only [Pi.one_apply, one_mul] using hvC)
  have hvib := hgen 1 (fun i : ℕ ↦ (i : ℝ) * R * T₀)
    (by simpa only [Pi.one_apply, one_mul] using hε0)
    (by simpa only [Pi.one_apply, one_mul] using hB) hv1 hviC
  simp only [Pi.one_apply, one_mul, mul_one, id_eq] at htr hrot hvib
  exact ⟨⟨htr.1, by rw [htr.2, integral_esbgkGaussianRot hδ hR hTeq, hIB,
      tsum_esbgkGaussianVib hT₀ hTeq, hIC]; ring⟩,
    ⟨hrot.1, by rw [hrot.2, integral_energy_esbgkGaussianRot hδ hR hTeq, hIεB,
      tsum_esbgkGaussianVib hT₀ hTeq, hIC]; ring⟩,
    ⟨hvib.1, by rw [hvib.2, integral_esbgkGaussianRot hδ hR hTeq, hIB,
      tsum_energy_esbgkGaussianVib hT₀ hTeq, hIiC]; ring⟩⟩

private lemma integrable_V_term {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq) (u : Vec3)
    (k₀ k₁ k₂ m : ℕ) (c : ℝ) :
    Integrable (fun v : Vec3 ↦ c * (velV R Teq u v 0 ^ k₀ * velV R Teq u v 1 ^ k₁ *
      velV R Teq u v 2 ^ k₂ * ‖velV R Teq u v‖ ^ (2 * m) * isoG ρ R Teq u v)) :=
  (integrable_V_pow_norm_sq (ρ := ρ) hR hTeq u m k₀ k₁ k₂).const_mul c

private lemma integrable_V_prod_norm {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq) (u : Vec3)
    (k₀ k₁ k₂ m : ℕ) :
    (∀ (b : Fin 3) (c : ℝ), Integrable (fun v : Vec3 ↦ c * (velV R Teq u v 0 ^ k₀ *
      velV R Teq u v 1 ^ k₁ * velV R Teq u v 2 ^ k₂ * ‖velV R Teq u v‖ ^ (2 * m) *
      velV R Teq u v b * isoG ρ R Teq u v))) ∧
    (∀ (a b : Fin 3) (c : ℝ), Integrable (fun v : Vec3 ↦ c * (velV R Teq u v 0 ^ k₀ *
      velV R Teq u v 1 ^ k₁ * velV R Teq u v 2 ^ k₂ * ‖velV R Teq u v‖ ^ (2 * m) *
      (velV R Teq u v a * velV R Teq u v b) * isoG ρ R Teq u v))) := by
  have hi := integrable_V_term (ρ := ρ) hR hTeq u; refine ⟨fun b c ↦ ?_, fun a b c ↦ ?_⟩
  · exact (hi (k₀ + e3 b 0) (k₁ + e3 b 1) (k₂ + e3 b 2) m c).congr (Filter.Eventually.of_forall
      fun v ↦ by
        dsimp only; rw [coord_eq_monomial (velV R Teq u v) b]; simp only [e3, pow_add]; ring)
  · exact (hi (k₀ + e3 a 0 + e3 b 0) (k₁ + e3 a 1 + e3 b 1) (k₂ + e3 a 2 + e3 b 2) m c).congr
      (Filter.Eventually.of_forall fun v ↦ by
        dsimp only; rw [coord_eq_monomial (velV R Teq u v) a, coord_eq_monomial (velV R Teq u v) b]
        simp only [e3, pow_add]; ring)

private lemma mul_matrixDoubleDot_outer_sub_one (p : ℝ) (w : Vec3) (A : Mat3) (q : ℝ) :
    p * matrixDoubleDot (outerProduct w w - 1) A * q =
      ∑ c : Fin 3, ∑ d : Fin 3, p * ((w c * w d - (1 : Mat3) c d) * A c d) * q := by
  rw [matrixDoubleDot_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ ↦ by simp only [Matrix.sub_apply, outerProduct_apply]

private lemma integrable_Φv_and_L {δ R T₀ ρ Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq)
    (u gradTeq : Vec3) (gradU : Mat3) (rρ : ℝ) (ru : Vec3) (rT : ℝ) (k₀ k₁ k₂ m : ℕ) :
    Integrable (fun v ↦ velV R Teq u v 0 ^ k₀ * velV R Teq u v 1 ^ k₁ * velV R Teq u v 2 ^ k₂ *
      ‖velV R Teq u v‖ ^ (2 * m) *
      (transportPhiV δ R T₀ ρ u Teq gradTeq gradU rρ ru rT v * isoG ρ R Teq u v)) ∧
    Integrable (fun v ↦ velV R Teq u v 0 ^ k₀ * velV R Teq u v 1 ^ k₁ * velV R Teq u v 2 ^ k₂ *
      ‖velV R Teq u v‖ ^ (2 * m) *
      (transportL δ R T₀ u Teq gradTeq gradU rT v * isoG ρ R Teq u v)) := by
  have hi := integrable_V_term (ρ := ρ) hR hTeq u
  have hinner : ∀ (w : Vec3) (n : ℕ) (c : ℝ), Integrable (fun v ↦ c * (velV R Teq u v 0 ^ k₀ *
      velV R Teq u v 1 ^ k₁ * velV R Teq u v 2 ^ k₂ * ‖velV R Teq u v‖ ^ (2 * n) *
      ⟪velV R Teq u v, w⟫ * isoG ρ R Teq u v)) := fun w n c ↦
    (integrable_sum_fin3 fun b ↦ (integrable_V_prod_norm (ρ := ρ) hR hTeq u k₀ k₁ k₂ n).1 b
      (c * w b)).congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_three]; simp only [star_trivial]; ring)
  set W : Vec3 := (R / Real.sqrt (R * Teq)) • gradTeq
  set cT : ℝ := -(adiabaticIndex δ R T₀ Teq - 1) * gradU.trace + rT / Teq
  have hD : Integrable (fun v ↦ velV R Teq u v 0 ^ k₀ * velV R Teq u v 1 ^ k₁ *
      velV R Teq u v 2 ^ k₂ * ‖velV R Teq u v‖ ^ (2 * m) *
      (matrixDoubleDot (outerProduct (velV R Teq u v) (velV R Teq u v) - 1) gradU *
        isoG ρ R Teq u v)) := (integrable_sum_fin3 fun a ↦ integrable_sum_fin3 fun b ↦
    (((integrable_V_prod_norm (ρ := ρ) hR hTeq u k₀ k₁ k₂ m).2 a b (gradU a b)).fun_add
      (hi k₀ k₁ k₂ m (-((1 : Mat3) a b * gradU a b))))).congr (Filter.Eventually.of_forall fun v ↦
        by dsimp only; rw [← mul_assoc, mul_matrixDoubleDot_outer_sub_one]
           refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)
  exact ⟨((((hinner W (m + 1) (1 / 2)).fun_add (hinner W m (-(5 / 2)))).fun_add hD).fun_add
      (((hi k₀ k₁ k₂ (m + 1) (cT / 2)).fun_add (hi k₀ k₁ k₂ m (rρ / ρ - 3 / 2 * cT))).fun_add
        (hinner ru m (1 / Real.sqrt (R * Teq))))).congr (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only [transportPhiV, W, cT]
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring),
    ((hinner W m 1).fun_add (hi k₀ k₁ k₂ m cT)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [transportL, W, cT]; ring)⟩

private lemma velocity_moments_L_and_Φv {δ R T₀ ρ Teq : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hTeq : 0 < Teq) (u gradTeq : Vec3) (gradU : Mat3) (rρ : ℝ) (ru : Vec3) (rT : ℝ) :
    let G := isoG ρ R Teq u; let V := velV R Teq u
    let W : Vec3 := (R / Real.sqrt (R * Teq)) • gradTeq
    let cT : ℝ := -(adiabaticIndex δ R T₀ Teq - 1) * gradU.trace + rT / Teq
    let Φv := transportPhiV δ R T₀ ρ u Teq gradTeq gradU rρ ru rT
    let L := transportL δ R T₀ u Teq gradTeq gradU rT
    (∫ v, L v * G v = cT * ρ) ∧ (∫ v, Φv v * G v = rρ) ∧
    (∀ a, ∫ v, V v a * (L v * G v) = ρ * W a) ∧
    (∀ a, ∫ v, V v a * (Φv v * G v) = ρ * ru a / Real.sqrt (R * Teq)) ∧
    (∀ a, ∫ v, (1 / 2) * ‖V v‖ ^ 2 * V v a * (Φv v * G v) =
      (5 / 2) * ρ * (W a + ru a / Real.sqrt (R * Teq))) ∧
    (∀ a b, ∫ v, V v a * V v b * (Φv v * G v) =
      ρ * (gradU a b + gradU b a + cT * (1 : Mat3) a b) + rρ * (1 : Mat3) a b) := by
  intro G V W cT Φv L; have hRT : 0 < R * Teq := mul_pos hR hTeq
  have hσ_ne : Real.sqrt (R * Teq) ≠ 0 := (Real.sqrt_pos.mpr hRT).ne'
  have hσ2 : Real.sqrt (R * Teq) ^ 2 = R * Teq := Real.sq_sqrt hRT.le
  have hPi := isoMatrix_posDef hRT; have hhi := integrable_V_term (ρ := ρ) hR hTeq u
  have hG0 : ∫ v, G v = ρ := integral_esbgkGaussianTr ρ u hPi
  have hIG : Integrable G := integrable_esbgkGaussianTr ρ u hPi
  have hVneg : ∀ v, V ((2 : ℝ) • u - v) = -V v := fun v ↦ by
    ext j; simp only [V, velV, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]; ring
  have hnorm2 : ∫ v, ‖V v‖ ^ 2 * G v = 3 * ρ := by
    have hke := integral_kineticEnergy_esbgkGaussianTr ρ u hPi
    rw [show ((R * Teq) • (1 : Mat3)).trace = 3 * (R * Teq) by simp [Matrix.trace]] at hke
    rw [show (fun v ↦ ‖V v‖ ^ 2 * G v) = fun v ↦ (2 / (R * Teq)) * ((1 / 2) * ‖v - u‖ ^ 2 * G v) by
      ext v; dsimp only [V, velV]
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow, hσ2]
      field_simp [hRT.ne'], integral_const_mul, hke]; field_simp [hRT.ne']
  have hVab : ∀ c d : Fin 3, ∫ v, V v c * V v d * G v = ρ * (1 : Mat3) c d := fun c d ↦ by
    rw [show (fun v ↦ V v c * V v d * G v) = fun v ↦ (R * Teq)⁻¹ * ((v c - u c) * (v d - u d) * G v)
      by ext v; dsimp only [V]; rw [velV_apply, velV_apply]; field_simp [hσ_ne, hRT.ne']; rw [hσ2],
      integral_const_mul, integral_outer_esbgkGaussianTr ρ u hPi c d, Matrix.smul_apply,
      smul_eq_mul]; field_simp [hRT.ne']
  have hV_nm_inner : ∀ (n : ℕ) (c : ℝ),
      (∀ a b : Fin 3, ∫ v, V v a * V v b * ‖V v‖ ^ (2 * n) * G v = if a = b then c * ρ else 0) →
      ∀ (a : Fin 3) (w : Vec3), ∫ v, V v a * ‖V v‖ ^ (2 * n) * ⟪V v, w⟫ * G v = c * ρ * w a := by
    intro n c hmom a w
    have hint : ∀ b, Integrable (fun v ↦ w b * (V v a * V v b * ‖V v‖ ^ (2 * n) * G v)) := fun b ↦
      ((integrable_V_prod_norm (ρ := ρ) hR hTeq u 0 0 0 n).2 a b (w b)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [pow_zero, one_mul, V, G]; ring)
    rw [show (fun v ↦ V v a * ‖V v‖ ^ (2 * n) * ⟪V v, w⟫ * G v) =
        fun v ↦ ∑ b : Fin 3, w b * (V v a * V v b * ‖V v‖ ^ (2 * n) * G v) by
      ext v; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_three]; simp only [star_trivial]; ring, integral_sum_fin3 hint]
    simp_rw [integral_const_mul, hmom]; fin_cases a <;> simp <;> ring
  have hV0_in := hV_nm_inner 0 1 fun a b ↦ by
    simpa only [mul_zero, pow_zero, mul_one, Matrix.one_apply, mul_ite, mul_zero, one_mul] using
      hVab a b
  have hV1_in := hV_nm_inner 1 5 fun a b ↦ by
    simp only [V, velV_apply]; exact integral_isoGaussian_V_outer_norm_sq hR hTeq u a b
  have hV2_in := hV_nm_inner 2 35 fun a b ↦ by
    simp only [V, velV_apply]; exact integral_isoGaussian_V_pair_norm_fourth hR hTeq u a b
  have hI_in : ∀ (a : Fin 3) (w : Vec3) (n : ℕ),
      Integrable (fun v ↦ V v a * ‖V v‖ ^ (2 * n) * ⟪V v, w⟫ * G v) := fun a w n ↦
    (integrable_sum_fin3 fun b ↦ (integrable_V_prod_norm (ρ := ρ) hR hTeq u 0 0 0 n).2 a b (w b))
      |>.congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [V, G]; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [star_trivial, pow_zero, one_mul]; ring)
  have hΦ_odd : ∀ (a : Fin 3) (n : ℕ) (c1 c2 : ℝ),
      (∀ w, ∫ v, V v a * ‖V v‖ ^ (2 * (n + 1)) * ⟪V v, w⟫ * G v = c2 * ρ * w a) →
      (∀ w, ∫ v, V v a * ‖V v‖ ^ (2 * n) * ⟪V v, w⟫ * G v = c1 * ρ * w a) →
      ∫ v, V v a * ‖V v‖ ^ (2 * n) * (Φv v * G v) =
        ((1 / 2) * c2 - (5 / 2) * c1) * ρ * W a + c1 * ρ * ru a / Real.sqrt (R * Teq) := by
    intro a n c1 c2 hm2 hm1
    have hIΦ : Integrable (fun v ↦ V v a * ‖V v‖ ^ (2 * n) * (Φv v * G v)) :=
      ((integrable_Φv_and_L (δ := δ) (T₀ := T₀) (ρ := ρ) hR hTeq u gradTeq gradU rρ ru rT
        (if a = 0 then 1 else 0) (if a = 1 then 1 else 0) (if a = 2 then 1 else 0) n).1).congr
        (Filter.Eventually.of_forall fun v ↦ by
          dsimp only [Φv, G]; rw [← coord_eq_monomial (V v) a])
    have hI1 := (hI_in a W (n + 1)).const_mul (1 / 2)
    have hI2 := (hI_in a W n).const_mul (-(5 / 2))
    have hI3 := (hI_in a ru n).const_mul (1 / Real.sqrt (R * Teq))
    let E : Vec3 → ℝ := fun v ↦ V v a * ‖V v‖ ^ (2 * n) *
      (matrixDoubleDot (outerProduct (V v) (V v) - 1) gradU +
        cT * ((1 / 2) * ‖V v‖ ^ 2 - 3 / 2) + rρ / ρ)
    have hsplit : ∀ v, V v a * ‖V v‖ ^ (2 * n) * (Φv v * G v) =
        ((1 / 2) * (V v a * ‖V v‖ ^ (2 * (n + 1)) * ⟪V v, W⟫ * G v) +
          (-(5 / 2)) * (V v a * ‖V v‖ ^ (2 * n) * ⟪V v, W⟫ * G v) +
          (1 / Real.sqrt (R * Teq)) * (V v a * ‖V v‖ ^ (2 * n) * ⟪V v, ru⟫ * G v)) +
        E v * G v := fun v ↦ by
      dsimp only [E, Φv, transportPhiV, V, W, cT]
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
    have hIev : Integrable (fun v ↦ E v * G v) :=
      (hIΦ.sub ((hI1.fun_add hI2).fun_add hI3)).congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [Pi.sub_apply]; linarith [hsplit v])
    rw [funext hsplit, integral_add ((hI1.fun_add hI2).fun_add hI3) hIev,
      integral_add (hI1.fun_add hI2) hI3, integral_add hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const_mul, hm2 W, hm1 W, hm1 ru,
      integral_isoGaussian_odd_zero ρ u _ E (fun v ↦ by
        dsimp only [E]; rw [hVneg v, PiLp.neg_apply, norm_neg, show outerProduct (-V v) (-V v) =
          outerProduct (V v) (V v) by ext p q; simp [outerProduct_apply]]; ring)]; ring
  have hΦ_even : ∀ (k₀ k₁ k₂ : ℕ) (P : Vec3 → ℝ) (i0 i2 iD : ℝ),
      (∀ v, P v = V v 0 ^ k₀ * V v 1 ^ k₁ * V v 2 ^ k₂) → (∀ v, P ((2 : ℝ) • u - v) = P v) →
      (∫ v, P v * G v = i0) → (∫ v, P v * ‖V v‖ ^ 2 * G v = i2) →
      (∑ c : Fin 3, ∑ d : Fin 3,
        (gradU c d * (∫ v, P v * V v c * V v d * G v) - ((1 : Mat3) c d * gradU c d) * i0) = iD) →
      ∫ v, P v * (Φv v * G v) = iD + (cT / 2) * i2 + (rρ / ρ - 3 / 2 * cT) * i0 := by
    intro k₀ k₁ k₂ P i0 i2 iD hPm hPev hPi0 hPi2 hPiD
    let D : Vec3 → ℝ := fun v ↦ P v * matrixDoubleDot (outerProduct (V v) (V v) - 1) gradU * G v
    let O : Vec3 → ℝ := fun v ↦ P v * (((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫ +
      ⟪V v, ru⟫ / Real.sqrt (R * Teq))
    have hIΦ : Integrable (fun v ↦ P v * (Φv v * G v)) :=
      ((integrable_Φv_and_L (δ := δ) (T₀ := T₀) (ρ := ρ) hR hTeq u gradTeq gradU rρ ru rT
        k₀ k₁ k₂ 0).1).congr (Filter.Eventually.of_forall fun v ↦ by
          dsimp only [Φv, G]; rw [← hPm v]; simp only [mul_zero, pow_zero, mul_one])
    have hcd : ∀ c d, Integrable (fun v ↦
        P v * ((V v c * V v d - (1 : Mat3) c d) * gradU c d) * G v) := fun c d ↦
      (((integrable_V_prod_norm (ρ := ρ) hR hTeq u k₀ k₁ k₂ 0).2 c d (gradU c d)).fun_add
        (hhi k₀ k₁ k₂ 0 (-((1 : Mat3) c d * gradU c d)))).congr (Filter.Eventually.of_forall
          fun v ↦ by dsimp only [V, G]; rw [← hPm v]; simp only [mul_zero, pow_zero, mul_one]; ring)
    have hID : Integrable D := (integrable_sum_fin3 fun c ↦ integrable_sum_fin3 (hcd c)).congr
      (Filter.Eventually.of_forall fun v ↦ (mul_matrixDoubleDot_outer_sub_one (P v) (V v) gradU
        (G v)).symm)
    have hI1 : Integrable (fun v ↦ (cT / 2) * (P v * ‖V v‖ ^ 2 * G v)) :=
      (hhi k₀ k₁ k₂ 1 (cT / 2)).congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [V, G]; rw [← hPm v])
    have hI2 : Integrable (fun v ↦ (rρ / ρ - 3 / 2 * cT) * (P v * G v)) :=
      (hhi k₀ k₁ k₂ 0 (rρ / ρ - 3 / 2 * cT)).congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [V, G]; rw [← hPm v]; simp only [mul_zero, pow_zero, mul_one])
    have hsplit : ∀ v, P v * (Φv v * G v) = O v * G v +
        (D v + ((cT / 2) * (P v * ‖V v‖ ^ 2 * G v) + (rρ / ρ - 3 / 2 * cT) * (P v * G v))) :=
      fun _ ↦ by dsimp only [O, D, Φv, transportPhiV, V, W, cT]; ring
    have hIodd : Integrable (fun v ↦ O v * G v) :=
      (hIΦ.sub (hID.fun_add (hI1.fun_add hI2))).congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [Pi.sub_apply]; linarith [hsplit v])
    have hD_val : ∫ v, D v = iD := by
      rw [show D = fun v ↦ ∑ c : Fin 3, ∑ d : Fin 3,
            P v * ((V v c * V v d - (1 : Mat3) c d) * gradU c d) * G v by
          ext v; exact mul_matrixDoubleDot_outer_sub_one (P v) (V v) gradU (G v),
        integral_sum_fin3 fun c ↦ integrable_sum_fin3 (hcd c)]
      simp_rw [fun c ↦ integral_sum_fin3 (hcd c)]
      rw [← hPiD]; refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show (fun v ↦ P v * ((V v c * V v d - (1 : Mat3) c d) * gradU c d) * G v) =
          fun v ↦ gradU c d * (P v * V v c * V v d * G v) -
            ((1 : Mat3) c d * gradU c d) * (P v * G v) by ext v; ring,
        integral_sub (((integrable_V_prod_norm (ρ := ρ) hR hTeq u k₀ k₁ k₂ 0).2 c d
          (gradU c d)).congr (Filter.Eventually.of_forall fun v ↦ by
            dsimp only [V, G]; rw [← hPm v]; simp only [mul_zero, pow_zero, mul_one]; ring))
          ((hhi k₀ k₁ k₂ 0 ((1 : Mat3) c d * gradU c d)).congr (Filter.Eventually.of_forall fun v ↦
            by dsimp only [V, G]; rw [← hPm v]; simp only [mul_zero, pow_zero, mul_one])),
        integral_const_mul, integral_const_mul, hPi0]
    rw [funext hsplit, integral_add hIodd (hID.fun_add (hI1.fun_add hI2)),
      integral_isoGaussian_odd_zero ρ u _ O (fun v ↦ by
        dsimp only [O]; rw [hPev v, hVneg v, norm_neg, inner_neg_left, inner_neg_left]; ring),
      zero_add, integral_add hID (hI1.fun_add hI2), hD_val, integral_add hI1 hI2,
      integral_const_mul, integral_const_mul, hPi2, hPi0]; ring
  have hIL0 := integrable_Φv_and_L (δ := δ) (T₀ := T₀) (ρ := ρ) hR hTeq u gradTeq gradU rρ ru rT
    0 0 0 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hIW : Integrable (fun v ↦ ⟪V v, W⟫ * G v) := (hIL0.2.sub (hIG.const_mul cT)).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.sub_apply, pow_zero, one_mul, mul_one, transportL, V, W, cT, G]; ring)
    rw [show (fun v ↦ L v * G v) = fun v ↦ ⟪V v, W⟫ * G v + cT * G v by
          ext v; dsimp only [L, transportL, V, W, cT]; ring, integral_add hIW (hIG.const_mul cT),
      integral_isoGaussian_odd_zero ρ u _ _ (fun v ↦ by rw [hVneg v, inner_neg_left]),
      zero_add, integral_const_mul, hG0]
  · have h := hΦ_even 0 0 0 (fun _ ↦ 1) ρ (3 * ρ) 0 (fun _ ↦ by simp) (fun _ ↦ rfl)
      (by simpa only [one_mul] using hG0) (by simpa only [one_mul] using hnorm2)
      (by simp_rw [one_mul, hVab]; simp [Fin.sum_univ_three])
    simp only [one_mul] at h; rw [h]; field_simp [hρ.ne']; ring
  · intro a
    rw [show (fun v ↦ V v a * (L v * G v)) = fun v ↦ V v a * ⟪V v, W⟫ * G v + cT * (V v a * G v) by
          ext v; dsimp only [L, transportL, V, W, cT]; ring,
      integral_add ((hI_in a W 0).congr (Filter.Eventually.of_forall fun _ ↦ by
        simp only [mul_zero, pow_zero, mul_one]))
        (((integrable_V_prod_norm (ρ := ρ) hR hTeq u 0 0 0 0).1 a cT).congr
          (Filter.Eventually.of_forall fun _ ↦ by
            simp only [pow_zero, one_mul, mul_one, V, G]; ring)),
      show ∫ v, V v a * ⟪V v, W⟫ * G v = ρ * W a by
        simpa only [mul_zero, pow_zero, mul_one, one_mul] using hV0_in a W,
      show (fun v ↦ cT * (V v a * G v)) = fun v ↦ (cT * V v a) * G v by ext v; ring,
      integral_isoGaussian_odd_zero ρ u _ _ (fun v ↦ by rw [hVneg v, PiLp.neg_apply]; ring),
      add_zero]
  · intro a; have h := hΦ_odd a 0 1 5 (hV1_in a) (hV0_in a)
    simp only [mul_zero, pow_zero, mul_one] at h; rw [h]; ring
  · intro a
    rw [show (fun v ↦ (1 / 2) * ‖V v‖ ^ 2 * V v a * (Φv v * G v)) =
        fun v ↦ (1 / 2) * (V v a * ‖V v‖ ^ (2 * 1) * (Φv v * G v)) by ext v; ring,
      integral_const_mul, hΦ_odd a 1 5 35 (hV2_in a) (hV1_in a)]; ring
  · intro a b
    let kab : Fin 3 → ℕ := fun j ↦ (if a = j then 1 else 0) + (if b = j then 1 else 0)
    have h := hΦ_even (kab 0) (kab 1) (kab 2) (fun v ↦ V v a * V v b) (ρ * (1 : Mat3) a b)
      (if a = b then 5 * ρ else 0) (ρ * (gradU a b + gradU b a))
      (fun v ↦ by
        rw [coord_eq_monomial (V v) a, coord_eq_monomial (V v) b]; simp only [kab, pow_add]; ring)
      (fun v ↦ by rw [hVneg v, PiLp.neg_apply, PiLp.neg_apply]; ring) (hVab a b)
      (by simp only [V, velV_apply]; exact integral_isoGaussian_V_outer_norm_sq hR hTeq u a b)
      (by simp only [V, G, isoG, velV_apply]
          simp_rw [integral_isoGaussian_V_fourth hR hTeq u a b _ _]
          fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, Matrix.one_apply] <;> ring)
    rw [h, Matrix.one_apply]; split_ifs <;> field_simp [hρ.ne'] <;> ring

private lemma kineticIntegral_rot_vib_aux {δ R T₀ ρ Teq : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hTeq : 0 < Teq) (u gradTeq : Vec3) (gradU : Mat3)
    (rρ : ℝ) (ru : Vec3) (rT : ℝ) :
    let MΦ := maxwellianTransportProd δ R T₀ ρ u Teq gradTeq gradU rρ ru rT
    kineticIntegral (fun v ε i ↦ ε * MΦ v ε i) =
      ρ * (δ / 2) * R * (-(adiabaticIndex δ R T₀ Teq - 1) * Teq * gradU.trace + rT) +
        (δ / 2) * R * Teq * rρ ∧
    kineticIntegral (fun v ε i ↦ (i : ℝ) * R * T₀ * MΦ v ε i) =
      ρ * cvVib R T₀ Teq * (-(adiabaticIndex δ R T₀ Teq - 1) * Teq * gradU.trace + rT) +
        eVib R T₀ Teq * rρ := by
  have hIv := integrable_Φv_and_L (δ := δ) (T₀ := T₀) (ρ := ρ)
    hR hTeq u gradTeq gradU rρ ru rT 0 0 0 0
  obtain ⟨hML, hMΦ, _, _, _, _⟩ :=
    velocity_moments_L_and_Φv (δ := δ) (T₀ := T₀) hR hρ hTeq u gradTeq gradU rρ ru rT
  have ht := (kineticIntegral_MΦ_triple (ρ := ρ) hδ hR hT₀ hTeq u gradTeq gradU rρ ru rT
    (wv := fun _ ↦ 1) (by simpa only [mul_zero, pow_zero, one_mul, mul_one] using hIv.1)
    (by simpa only [mul_zero, pow_zero, one_mul, mul_one] using hIv.2)).2
  have hr := ht.1.2; have hv := ht.2.2; simp only [one_mul] at hr hv
  exact ⟨by rw [hr, hMΦ, hML, eRot_apply]; field_simp [hTeq.ne']; ring,
    by rw [hv, hMΦ, hML]; field_simp [hTeq.ne']; ring⟩

/-- Rotational energy moment of `ℳ Φ` (Chapman–Enskog rotational temperature balance). -/
theorem kineticIntegral_rot_maxwellianTransport {δ R T₀ ρ Teq : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hTeq : 0 < Teq)
    (u gradTeq : EuclideanSpace ℝ (Fin 3)) (gradU : Matrix (Fin 3) (Fin 3) ℝ)
    (rρ : ℝ) (ru : EuclideanSpace ℝ (Fin 3)) (rT : ℝ) :
    kineticIntegral (fun v ε i ↦ ε * (localMaxwellianParam δ R T₀ ρ u Teq v ε i *
      maxwellianTransportFactor δ R T₀ ρ u Teq gradTeq gradU rρ ru rT v ε i)) =
      ρ * (δ / 2) * R * (-(adiabaticIndex δ R T₀ Teq - 1) * Teq * gradU.trace + rT) +
        (δ / 2) * R * Teq * rρ :=
  (kineticIntegral_rot_vib_aux hδ hR hT₀ hρ hTeq u gradTeq gradU rρ ru rT).1

/-- Vibrational energy moment of `ℳ Φ` (Chapman–Enskog vibrational temperature balance). -/
theorem kineticIntegral_vib_maxwellianTransport {δ R T₀ ρ Teq : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hTeq : 0 < Teq)
    (u gradTeq : EuclideanSpace ℝ (Fin 3)) (gradU : Matrix (Fin 3) (Fin 3) ℝ)
    (rρ : ℝ) (ru : EuclideanSpace ℝ (Fin 3)) (rT : ℝ) :
    kineticIntegral (fun v ε i ↦ (i : ℝ) * R * T₀ * (localMaxwellianParam δ R T₀ ρ u Teq v ε i *
      maxwellianTransportFactor δ R T₀ ρ u Teq gradTeq gradU rρ ru rT v ε i)) =
      ρ * cvVib R T₀ Teq * (-(adiabaticIndex δ R T₀ Teq - 1) * Teq * gradU.trace + rT) +
        eVib R T₀ Teq * rρ :=
  (kineticIntegral_rot_vib_aux hδ hR hT₀ hρ hTeq u gradTeq gradU rρ ru rT).2

/-- Stress-tensor moment of `ℳ Φ` (Chapman–Enskog Navier–Stokes viscous stress). -/
theorem kineticIntegral_stress_maxwellianTransport {δ R T₀ ρ Teq : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hTeq : 0 < Teq)
    (u gradTeq : EuclideanSpace ℝ (Fin 3)) (gradU : Matrix (Fin 3) (Fin 3) ℝ)
    (rρ : ℝ) (ru : EuclideanSpace ℝ (Fin 3)) (rT : ℝ) (a b : Fin 3) :
    kineticIntegral (fun v ε i ↦ (v a - u a) * (v b - u b) *
      (localMaxwellianParam δ R T₀ ρ u Teq v ε i *
        maxwellianTransportFactor δ R T₀ ρ u Teq gradTeq gradU rρ ru rT v ε i)) =
      ρ * R * Teq * (gradU a b + gradU b a -
        (adiabaticIndex δ R T₀ Teq - 1) * gradU.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) +
        (ρ * R * rT + R * Teq * rρ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
  have hRT : 0 < R * Teq := mul_pos hR hTeq
  have hscale : ∀ v, (v a - u a) * (v b - u b) =
      (R * Teq) * (velV R Teq u v a * velV R Teq u v b) := fun v ↦ by
    rw [velV_apply, velV_apply]; field_simp [(Real.sqrt_pos.mpr hRT).ne']
    rw [Real.sq_sqrt hRT.le]; ring
  have hmono : ∀ v, velV R Teq u v a * velV R Teq u v b = velV R Teq u v 0 ^ (e3 a 0 + e3 b 0) *
      velV R Teq u v 1 ^ (e3 a 1 + e3 b 1) * velV R Teq u v 2 ^ (e3 a 2 + e3 b 2) := fun v ↦ by
    rw [coord_eq_monomial _ a, coord_eq_monomial _ b]; simp only [e3, pow_add]; ring
  have hIv := integrable_Φv_and_L (δ := δ) (T₀ := T₀) (ρ := ρ) hR hTeq u gradTeq gradU rρ ru rT
    (e3 a 0 + e3 b 0) (e3 a 1 + e3 b 1) (e3 a 2 + e3 b 2) 0
  obtain ⟨_, _, _, _, _, hMab⟩ :=
    velocity_moments_L_and_Φv (δ := δ) (T₀ := T₀) hR hρ hTeq u gradTeq gradU rρ ru rT
  let Φv := transportPhiV δ R T₀ ρ u Teq gradTeq gradU rρ ru rT; let G := isoG ρ R Teq u
  have h := (kineticIntegral_MΦ_triple (ρ := ρ) hδ hR hT₀ hTeq u gradTeq gradU rρ ru rT
    (wv := fun v ↦ (v a - u a) * (v b - u b))
    ((hIv.1.const_mul (R * Teq)).congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [hscale v, hmono v]; simp only [mul_zero, pow_zero, mul_one]; ring))
    ((hIv.2.const_mul (R * Teq)).congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [hscale v, hmono v]; simp only [mul_zero, pow_zero, mul_one]; ring))).1.2
  rw [show kineticIntegral _ = _ from h, show (fun v ↦ (v a - u a) * (v b - u b) * (Φv v * G v)) =
      fun v ↦ (R * Teq) * (velV R Teq u v a * velV R Teq u v b * (Φv v * G v)) by
      ext v; rw [hscale v]; ring, integral_const_mul, hMab a b]; field_simp [hTeq.ne']; ring

/-- Heat-flux moment of `ℳ Φ` (Chapman–Enskog Fourier heat conduction). -/
theorem kineticIntegral_heatFlux_maxwellianTransport {δ R T₀ ρ Teq : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hTeq : 0 < Teq)
    (u gradTeq : EuclideanSpace ℝ (Fin 3)) (gradU : Matrix (Fin 3) (Fin 3) ℝ)
    (rρ : ℝ) (ru : EuclideanSpace ℝ (Fin 3)) (rT : ℝ) (a : Fin 3) :
    kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * (v a - u a) *
      (localMaxwellianParam δ R T₀ ρ u Teq v ε i *
        maxwellianTransportFactor δ R T₀ ρ u Teq gradTeq gradU rρ ru rT v ε i)) =
      ρ * R * Teq * cpTot δ R T₀ Teq * gradTeq a +
        ρ * (eTot δ R T₀ Teq + R * Teq) * ru a := by
  have hRT : 0 < R * Teq := mul_pos hR hTeq
  let σ := Real.sqrt (R * Teq); have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr hRT).ne'
  let MΦ := maxwellianTransportProd δ R T₀ ρ u Teq gradTeq gradU rρ ru rT
  let Φv := transportPhiV δ R T₀ ρ u Teq gradTeq gradU rρ ru rT
  let L := transportL δ R T₀ u Teq gradTeq gradU rT; let G := isoG ρ R Teq u
  have hVa : ∀ v, v a - u a = σ * velV R Teq u v a := fun v ↦ by
    dsimp only [σ]; rw [velV_apply]; field_simp [hσ_ne]
  have hVn2 : ∀ v, (1 / 2) * ‖v - u‖ ^ 2 * (v a - u a) = (R * Teq * σ) *
      ((1 / 2) * ‖velV R Teq u v‖ ^ 2 * velV R Teq u v a) := fun v ↦ by
    rw [hVa v, show ‖velV R Teq u v‖ ^ 2 = ‖v - u‖ ^ 2 / (R * Teq) by
      dsimp only [velV]; rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div,
        inv_pow, Real.sq_sqrt hRT.le, div_eq_inv_mul]]; field_simp [hRT.ne']
  have hIv := integrable_Φv_and_L (δ := δ) (T₀ := T₀) (ρ := ρ) hR hTeq u gradTeq gradU rρ ru rT
    (e3 a 0) (e3 a 1) (e3 a 2)
  obtain ⟨_, _, hMLa, hMΦa, hMΦ3a, _⟩ :=
    velocity_moments_L_and_Φv (δ := δ) (T₀ := T₀) hR hρ hTeq u gradTeq gradU rρ ru rT
  have htr := (kineticIntegral_MΦ_triple (ρ := ρ) hδ hR hT₀ hTeq u gradTeq gradU rρ ru rT
    (wv := fun v ↦ (1 / 2) * ‖v - u‖ ^ 2 * (v a - u a))
    (((hIv 1).1.const_mul ((1 / 2) * (R * Teq * σ))).congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [hVn2 v, ← coord_eq_monomial (velV R Teq u v) a]; simp only [mul_one]; ring))
    (((hIv 1).2.const_mul ((1 / 2) * (R * Teq * σ))).congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [hVn2 v, ← coord_eq_monomial (velV R Teq u v) a]
      simp only [mul_one]; ring))).1
  have hrv := (kineticIntegral_MΦ_triple (ρ := ρ) hδ hR hT₀ hTeq u gradTeq gradU rρ ru rT
    (wv := fun v ↦ v a - u a)
    (((hIv 0).1.const_mul σ).congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [hVa v, ← coord_eq_monomial (velV R Teq u v) a]
      simp only [mul_zero, pow_zero, mul_one]; ring))
    (((hIv 0).2.const_mul σ).congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [hVa v, ← coord_eq_monomial (velV R Teq u v) a]
      simp only [mul_zero, pow_zero, mul_one]; ring))).2
  rw [show (fun (v : Vec3) (ε : ℝ) (i : ℕ) ↦ ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        (v a - u a) * MΦ v ε i) = fun v ε i ↦ ((1 / 2) * ‖v - u‖ ^ 2 * (v a - u a) * MΦ v ε i +
        (v a - u a) * ε * MΦ v ε i) + (v a - u a) * ((i : ℝ) * R * T₀) * MΦ v ε i by
      ext v ε i; ring,
    kineticIntegral_add (htr.1.add hrv.1.1) hrv.2.1, kineticIntegral_add htr.1 hrv.1.1,
    htr.2, hrv.1.2, hrv.2.2,
    show (fun v ↦ (1 / 2) * ‖v - u‖ ^ 2 * (v a - u a) * (Φv v * G v)) = fun v ↦ (R * Teq * σ) *
      ((1 / 2) * ‖velV R Teq u v‖ ^ 2 * velV R Teq u v a * (Φv v * G v)) by
        ext v; rw [hVn2 v]; ring,
    show (fun v ↦ (v a - u a) * (Φv v * G v)) = fun v ↦ σ * (velV R Teq u v a * (Φv v * G v)) by
      ext v; rw [hVa v]; ring,
    show (fun v ↦ (v a - u a) * (L v * G v)) = fun v ↦ σ * (velV R Teq u v a * (L v * G v)) by
      ext v; rw [hVa v]; ring,
    integral_const_mul, integral_const_mul, integral_const_mul, hMΦ3a a, hMΦa a, hMLa a,
    cpTot_apply, cvTot_apply, cvTr_apply, cvRot_apply, eTot_apply, eTr_apply, eRot_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hσ_ne]; ring

/-! ### 5. Compact-Interval $C^2$ Taylor Bounds for `eVib`, `cvVib`, and `relaxationTempVib` -/

private lemma contDiffOn_cvVib_two {R T₀ : ℝ} (hT₀ : 0 < T₀) :
    ContDiffOn ℝ 2 (cvVib R T₀) (Ioi 0) := fun T (hT : 0 < T) ↦ by
  have hexp : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (T₀ / t)) T :=
    ((contDiffAt_const (c := T₀)).div contDiffAt_id hT.ne').exp
  have hprod : ContDiffAt ℝ 2 (fun t : ℝ ↦
      R * (T₀ ^ 2 / t ^ 2) * (Real.exp (T₀ / t) / (Real.exp (T₀ / t) - 1) ^ 2)) T :=
    ((contDiffAt_const (c := R)).mul ((contDiffAt_const (c := T₀ ^ 2)).div (contDiffAt_id.pow 2)
      (pow_ne_zero 2 hT.ne'))).mul (hexp.div ((hexp.sub contDiffAt_const).pow 2)
        (pow_ne_zero 2 (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hT))).ne'))
  exact (hprod.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (cvVib_apply R T₀))).contDiffWithinAt

private lemma mvt_Icc_eq {f f' : ℝ → ℝ} {TMin TMax : ℝ} (hTMin : 0 < TMin)
    (hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    {a b c : ℝ} (ha : a ∈ Icc TMin TMax) (hb : b ∈ Icc TMin TMax) :
    ∃ ξ ∈ Icc TMin TMax, |ξ - c| ≤ |a - c| + |b - c| ∧ f a - f b = f' ξ * (a - b) := by
  have hlt : ∀ {x y : ℝ}, x < y → x ∈ Icc TMin TMax → y ∈ Icc TMin TMax →
      ∃ ξ ∈ Icc TMin TMax, |ξ - c| ≤ |x - c| + |y - c| ∧ f y - f x = f' ξ * (y - x) := by
    intro x y hxy hx hy
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (fun z hz ↦ (hf z (lt_of_lt_of_le hTMin
        (le_trans hx.1 hz.1))).continuousAt.continuousWithinAt)
      (fun z hz ↦ hf z (lt_of_lt_of_le hTMin (le_trans hx.1 hz.1.le)))
    refine ⟨ξ, ⟨le_trans hx.1 hξ.1.le, le_trans hξ.2.le hy.2⟩,
      abs_le.mpr ⟨by linarith [neg_abs_le (x - c), abs_nonneg (y - c), hξ.1],
        by linarith [le_abs_self (y - c), abs_nonneg (x - c), hξ.2]⟩,
      by have := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hslope; linarith⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ξ, hξ, hd, he⟩ := hlt hab ha hb; exact ⟨ξ, hξ, hd, by linarith⟩
  · exact ⟨a, ha, by linarith [abs_nonneg (a - c)], by ring⟩
  · obtain ⟨ξ, hξ, hd, he⟩ := hlt hba hb ha; exact ⟨ξ, hξ, by linarith, he⟩

/-- `c_v^{vib}` is Lipschitz on any compact positive temperature interval `[TMin, TMax]`. -/
theorem cvVib_lipschitz_Icc {R T₀ TMin TMax : ℝ} (hT₀ : 0 < T₀) (hTMin : 0 < TMin) :
    ∃ L ≥ 0, ∀ T₁ ∈ Icc TMin TMax, ∀ T₂ ∈ Icc TMin TMax,
      |cvVib R T₀ T₁ - cvVib R T₀ T₂| ≤ L * |T₁ - T₂| := by
  have hsub : Icc TMin TMax ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le hTMin hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((contDiffOn_cvVib_two (R := R) hT₀).continuousOn_deriv_of_isOpen isOpen_Ioi
      (by norm_num)).mono hsub)
  refine ⟨max M 0, le_max_right M 0, fun T₁ hT₁ T₂ hT₂ ↦ ?_⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := cvVib R T₀) (f' := deriv (cvVib R T₀)) (s := Icc TMin TMax) (C := max M 0)
    (fun x hx ↦ ((hasDerivAt_cvVib hT₀ (hsub hx)).differentiableAt.hasDerivAt).hasDerivWithinAt)
    (fun x hx ↦ le_trans (hM x hx) (le_max_left M 0)) (convex_Icc TMin TMax) hT₂ hT₁

/-- First-order Taylor remainder bound for `e_{vib}(T₁) - e_{vib}(T₂)` expanded about `T_{eq}` on
a compact positive temperature interval `[TMin, TMax]`. -/
theorem eVib_diff_taylor_Icc {R T₀ TMin TMax : ℝ} (hT₀ : 0 < T₀) (hTMin : 0 < TMin) :
    ∃ C ≥ 0, ∀ T₁ ∈ Icc TMin TMax, ∀ T₂ ∈ Icc TMin TMax, ∀ Teq ∈ Icc TMin TMax,
      |eVib R T₀ T₁ - eVib R T₀ T₂ - cvVib R T₀ Teq * (T₁ - T₂)| ≤
        C * (|T₁ - Teq| + |T₂ - Teq|) * |T₁ - T₂| := by
  obtain ⟨L, hL0, hL⟩ := cvVib_lipschitz_Icc (R := R) (TMax := TMax) hT₀ hTMin
  refine ⟨L, hL0, fun T₁ hT₁ T₂ hT₂ Teq hTeq ↦ ?_⟩
  obtain ⟨ξ, hξ, hξ_d, hslope⟩ := mvt_Icc_eq hTMin (fun _ hx ↦ hasDerivAt_eVib hT₀ hx) hT₁ hT₂
  rw [hslope, show cvVib R T₀ ξ * (T₁ - T₂) - cvVib R T₀ Teq * (T₁ - T₂) =
      (cvVib R T₀ ξ - cvVib R T₀ Teq) * (T₁ - T₂) by ring, abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (hL ξ hξ Teq hTeq) (abs_nonneg _)) ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ_d (abs_nonneg _)) hL0

/-- Second-order Taylor bound for `c_v^{vib}` on a compact positive temperature interval
`[TMin, TMax]`. -/
theorem cvVib_taylor_Icc {R T₀ TMin TMax : ℝ} (hT₀ : 0 < T₀) (hTMin : 0 < TMin) :
    ∃ C ≥ 0, ∀ T₁ ∈ Icc TMin TMax, ∀ T₂ ∈ Icc TMin TMax,
      |cvVib R T₀ T₁ - cvVib R T₀ T₂ - deriv (cvVib R T₀) T₂ * (T₁ - T₂)| ≤
        C * (T₁ - T₂) ^ 2 := by
  have hsub : Icc TMin TMax ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le hTMin hx.1
  have h1 : ContDiffOn ℝ 1 (deriv (cvVib R T₀)) (Ioi 0) :=
    (contDiffOn_cvVib_two (R := R) hT₀).deriv_of_isOpen isOpen_Ioi (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub)
  refine ⟨max M 0, le_max_right M 0, fun T₁ hT₁ T₂ hT₂ ↦ ?_⟩
  obtain ⟨ξ, hξ, hξ_d, hslope⟩ := mvt_Icc_eq hTMin
    (fun _ hx ↦ (hasDerivAt_cvVib hT₀ hx).differentiableAt.hasDerivAt) hT₁ hT₂ (c := T₂)
  rw [sub_self, abs_zero, add_zero] at hξ_d
  have hlip : |deriv (cvVib R T₀) ξ - deriv (cvVib R T₀) T₂| ≤ max M 0 * |ξ - T₂| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv (cvVib R T₀)) (f' := deriv (deriv (cvVib R T₀))) (s := Icc TMin TMax)
      (C := max M 0) (fun x hx ↦ ((h1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioi.mem_nhds (hsub hx))).hasDerivAt.hasDerivWithinAt)
      (fun x hx ↦ le_trans (hM x hx) (le_max_left M 0)) (convex_Icc TMin TMax) hT₂ hξ
  rw [hslope, show deriv (cvVib R T₀) ξ * (T₁ - T₂) - deriv (cvVib R T₀) T₂ * (T₁ - T₂) =
      (deriv (cvVib R T₀) ξ - deriv (cvVib R T₀) T₂) * (T₁ - T₂) by ring, abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_right hlip (abs_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hξ_d (le_max_right M 0)) (abs_nonneg _)) ?_
  rw [mul_assoc, ← sq, sq_abs]

/-- First-order expansion bound for the vibrational relaxation temperature `T_{vib}^{rel}` around
`T_{vib} + (τ / (Z_{vib} τ_C))(T_{tr} - T_{vib})` on a compact positive temperature interval
`[TMin, TMax]`. -/
theorem relaxationTempVib_taylor_Icc {R T₀ τ Zvib τc TMin TMax : ℝ}
    (hR : 0 < R) (hT₀ : 0 < T₀) (hTMin : 0 < TMin) :
    ∃ C ≥ 0, ∀ Ttr ∈ Icc TMin TMax, ∀ Tvib ∈ Icc TMin TMax, ∀ Teq ∈ Icc TMin TMax,
      relaxationTempVib R T₀ τ Zvib τc Ttr Tvib ∈ Icc TMin TMax →
      0 < relaxationEnergyVib R T₀ τ Zvib τc Ttr Tvib →
      |relaxationTempVib R T₀ τ Zvib τc Ttr Tvib -
        (Tvib + (τ / (Zvib * τc)) * (Ttr - Tvib))| ≤
        C * (|Ttr - Teq| + |Tvib - Teq|) * |Ttr - Tvib| := by
  obtain ⟨L, hL0, hL⟩ := cvVib_lipschitz_Icc (R := R) (TMax := TMax) hT₀ hTMin
  set α := τ / (Zvib * τc); set cMin := cvVib R T₀ TMin; set cMax := max (cvVib R T₀ TMax) cMin
  have hcMin : 0 < cMin := cvVib_pos hR hT₀ hTMin
  have hcMax : 0 < cMax := lt_of_lt_of_le hcMin (le_max_right _ _)
  let C : ℝ := (|α| * L / cMin) * (|α| * (cMax / cMin) + 3)
  refine ⟨C, by positivity, fun Ttr hTtr Tvib hTvib Teq hTeq hTrel hErel ↦ ?_⟩
  set Trel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
  have heq : eVib R T₀ Trel - eVib R T₀ Tvib = α * (eVib R T₀ Ttr - eVib R T₀ Tvib) := by
    rw [show eVib R T₀ Trel = relaxationEnergyVib R T₀ τ Zvib τc Ttr Tvib by
      dsimp only [Trel]; rw [relaxationTempVib_apply]; exact eVib_eVibInv hR hT₀ hErel,
      relaxationEnergyVib_apply]; ring
  obtain ⟨ξ₁, hξ₁, hξ₁_d, hs1⟩ := mvt_Icc_eq hTMin (fun _ hx ↦ hasDerivAt_eVib hT₀ hx)
    hTrel hTvib (c := Teq)
  obtain ⟨ξ₂, hξ₂, hξ₂_d, hs2⟩ := mvt_Icc_eq hTMin (fun _ hx ↦ hasDerivAt_eVib hT₀ hx)
    hTtr hTvib (c := Teq)
  rw [hs1, hs2] at heq; have hmono := (strictMonoOn_cvVib hR hT₀).monotoneOn
  have hc1_ge : cMin ≤ cvVib R T₀ ξ₁ := hmono hTMin (lt_of_lt_of_le hTMin hξ₁.1) hξ₁.1
  have hc1 : 0 < cvVib R T₀ ξ₁ := lt_of_lt_of_le hcMin hc1_ge
  have hc2_le : cvVib R T₀ ξ₂ ≤ cMax := le_trans (hmono (lt_of_lt_of_le hTMin hξ₂.1)
    (lt_of_lt_of_le hTMin (le_trans hTtr.1 hTtr.2)) hξ₂.2) (le_max_left _ _)
  have hc2 : 0 < cvVib R T₀ ξ₂ := cvVib_pos hR hT₀ (lt_of_lt_of_le hTMin hξ₂.1)
  have hrel_step : |Trel - Tvib| ≤ |α| * (cMax / cMin) * (|Ttr - Teq| + |Tvib - Teq|) := by
    have h1 : |Trel - Tvib| = |α| * (cvVib R T₀ ξ₂ / cvVib R T₀ ξ₁) * |Ttr - Tvib| := by
      have := congrArg abs heq; simp only [abs_mul, abs_of_pos hc1, abs_of_pos hc2] at this
      field_simp [hc1.ne']; linarith
    have htri : |Ttr - Tvib| ≤ |Ttr - Teq| + |Tvib - Teq| := by
      have := abs_sub_le Ttr Teq Tvib; rwa [abs_sub_comm Teq Tvib] at this
    rw [h1]; exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div₀ hcMax.le hc2_le hcMin hc1_ge) (abs_nonneg _)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left htri (by positivity))
  have hξ_diff : |ξ₂ - ξ₁| ≤ (|α| * (cMax / cMin) + 3) * (|Ttr - Teq| + |Tvib - Teq|) := by
    have h1 : |ξ₂ - ξ₁| ≤ |ξ₂ - Teq| + |ξ₁ - Teq| := by
      have := abs_sub_le ξ₂ Teq ξ₁; rwa [abs_sub_comm Teq ξ₁] at this
    linarith [abs_sub_le Trel Tvib Teq, abs_nonneg (Ttr - Teq), abs_nonneg (Tvib - Teq)]
  have hmain : |Trel - (Tvib + α * (Ttr - Tvib))| =
      |α| * |cvVib R T₀ ξ₂ - cvVib R T₀ ξ₁| / cvVib R T₀ ξ₁ * |Ttr - Tvib| := by
    have := congrArg abs (show cvVib R T₀ ξ₁ * (Trel - (Tvib + α * (Ttr - Tvib))) =
      α * (cvVib R T₀ ξ₂ - cvVib R T₀ ξ₁) * (Ttr - Tvib) by linarith)
    simp only [abs_mul, abs_of_pos hc1] at this; field_simp [hc1.ne']; linarith
  rw [hmain]
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (hL ξ₂ hξ₂ ξ₁ hξ₁) (abs_nonneg _)) hcMin hc1_ge) (abs_nonneg _)) ?_
  rw [show |α| * (L * |ξ₂ - ξ₁|) / cMin * |Ttr - Tvib| =
      |α| * L / cMin * |ξ₂ - ξ₁| * |Ttr - Tvib| by ring]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hξ_diff (by positivity)) (abs_nonneg _)) ?_
  dsimp only [C]; ring_nf; exact le_rfl

end Papers.arxiv_2202_10906

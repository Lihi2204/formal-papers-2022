module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Pijnenburg, Giulia Cusin, Cyril
   Pitrou, Jean-Philippe Uzan, "Rutherford scattering of quantum and classical fields",
   arXiv:2211.14113 (v1), https://arxiv.org/abs/2211.14113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_14113.AsymptoticRegimes
public import Papers.arxiv_2211_14113.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2211_14113.BornAndCrossSection

/-!
# Distorted Probability Currents, Interference Oscillations, and Backreaction Subtraction

Formalization of the probability-current and interference analysis of Pijnenburg, Cusin, Pitrou,
and Uzan, *Rutherford scattering of quantum and classical fields* (`arXiv:2211.14113v1`), proved
under standard Lean axioms: exact probability currents of the logarithmically distorted incoming
plane wave and distorted outgoing spherical Coulomb wave, $1 / r$ tail estimates and asymptotic
cross-section recovery, bilinear current decomposition and non-vanishing interference, exact
radial interference current and orthoradial oscillation wavelength, spatial detector-window
averaging, and backreaction-subtracted outgoing currents.

## Main declarations
- `probCurrent_distortedPlaneWave3D`, `probCurrent_distortedPlaneWave3D_spherical`,
  `norm_sq_probCurrent_distortedPlaneWave3D`, `isBigO_norm_probCurrent_distortedPlaneWave3D_sub`,
  `tendsto_norm_probCurrent_distortedPlaneWave3D_ray`
- `probCurrent_distortedScatteredWave3D`, `inner_probCurrent_distortedScatteredWave3D_radialUnit`,
  `isBigO_distortedScatteredFluxRatio_sub_rutherfordCrossSection`,
  `tendsto_distortedScatteredFluxRatio_rutherfordCrossSection`,
  `isBigO_distortedFluxRatio_sub_rutherfordCrossSection`,
  `tendsto_distortedFluxRatio_rutherfordCrossSection`
- `probCurrent_add`, `interferenceCurrent_comm`, `probCurrent_sub`,
  `exists_probCurrent_plane_add_spherical_sub_ne`
- `interferencePhase`, `orthoradialWavelength`,
  `inner_interferenceCurrent_distorted_radialUnit`,
  `inner_interferenceCurrent_distorted_radialUnit_coulombPhaseShift`,
  `isBigO_inner_interferenceCurrent_distorted_ray_sub`
- `deriv_interferencePhase_theta`, `one_div_mul_deriv_interferencePhase_eq`,
  `two_pi_div_orthoradial_deriv_interferencePhase`,
  `orthoradialWavelength_gt_div_two_sin_of_lt_rho_mul_angularVar`,
  `orthoradialWavelength_gt_two_pi_div_of_sin_le_half`,
  `tendsto_orthoradialWavelength_nhdsGT_zero_of_lt_rho_mul_angularVar`,
  `abs_average_cos_oscillation_le`, `tendsto_average_cos_oscillation_atTop`
- `backreactionWave3D`, `distortedPlaneWaveBackreaction3D_eq_add`,
  `probCurrent_backreactionWave3D`,
  `exactWavefunction_sub_distortedPlaneWave3D_ray`,
  `exactWavefunction_sub_distortedPlaneWaveBackreaction3D_ray`,
  `exactOutgoingCurrent_sub_exactOutgoingCurrentBackreaction`,
  `inner_interferenceCurrent_distortedScattered_backreaction_radialUnit`

## Source correspondence
- `DraftRutherford.tex` (`arXiv:2211.14113v1`):
  Section 2 (lines 214–219), Section 3.2 (eqs. `JinDistPW`–(25), lines 358–372), and
  Section 3.5 (, eqs. `splitcur`–(33), lines 448–501).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2211_14113

open Asymptotics Complex Filter InnerProductSpace MeasureTheory Real Set
open scoped ContDiff Real Topology

/-! ### 1. Off-Axis Geometry and Phase-Modulated Current Calculus -/

private lemma norm_pos_of_cylindricalRadius_ne_zero {x : Vec3} (hρ : cylindricalRadius x ≠ 0) :
    0 < ‖x‖ := by
  have hρ_pos : 0 < cylindricalRadius x :=
    lt_of_le_of_ne (cylindricalRadius_nonneg x) hρ.symm
  have hsq := norm_sq_eq_cylindricalRadius_sq_add x
  have hpos : 0 < ‖x‖ ^ 2 := by nlinarith [sq_pos_of_pos hρ_pos, sq_nonneg (x 2)]
  nlinarith [norm_nonneg x]

private lemma norm_sub_z_pos_of_cylindricalRadius_ne_zero {x : Vec3}
    (hρ : cylindricalRadius x ≠ 0) :
    0 < ‖x‖ - x 2 := by
  have hρ_pos : 0 < cylindricalRadius x :=
    lt_of_le_of_ne (cylindricalRadius_nonneg x) hρ.symm
  have hprod : (‖x‖ + x 2) * (‖x‖ - x 2) = cylindricalRadius x ^ 2 := by
    rw [← parabolicXi_def, ← parabolicZeta_def, parabolicXi_mul_parabolicZeta, sq_cylindricalRadius]
  have hxi : 0 ≤ ‖x‖ + x 2 := by rw [← parabolicXi_def]; exact parabolicXi_nonneg x
  have hzeta : 0 ≤ ‖x‖ - x 2 := by rw [← parabolicZeta_def]; exact parabolicZeta_nonneg x
  nlinarith [sq_pos_of_pos hρ_pos]

private lemma radialUnit_sub_unitZ_eq {x : Vec3} (hρ : cylindricalRadius x ≠ 0) :
    radialUnit x - unitZ =
      ((‖x‖ - x 2) / ‖x‖) • radialUnit x + (cylindricalRadius x / ‖x‖) • polarUnit x := by
  have hx : ‖x‖ ≠ 0 := (norm_pos_of_cylindricalRadius_ne_zero hρ).ne'
  rw [unitZ_eq_radialUnit_sub_polarUnit hρ]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hx]
  ring

private lemma hasFDerivAt_norm_vec3 {x : Vec3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Vec3 ↦ ‖y‖) (innerSL ℝ (radialUnit x)) x := by
  have hcomp : HasFDerivAt (fun y : Vec3 ↦ √(‖y‖ ^ 2))
      ((1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show (fun y : Vec3 ↦ √(‖y‖ ^ 2)) = fun y ↦ ‖y‖ from funext fun y ↦
    Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x)] at hcomp
  refine hcomp.congr_fderiv (by
    ext v
    simp only [smul_apply, innerSL_apply_apply, radialUnit_def, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp)

private lemma hasFDerivAt_z_coord (x : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ y 2) (innerSL ℝ unitZ) x :=
  (innerSL ℝ unitZ).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp)

private lemma hasFDerivAt_norm_sub_z {x : Vec3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Vec3 ↦ ‖y‖ - y 2) (innerSL ℝ (radialUnit x - unitZ)) x :=
  ((hasFDerivAt_norm_vec3 hx).sub (hasFDerivAt_z_coord x)).congr_fderiv (by
    ext v; simp)

private lemma hasFDerivAt_inv_norm_sub_z {x : Vec3} (hρ : cylindricalRadius x ≠ 0) :
    HasFDerivAt (fun y : Vec3 ↦ (‖y‖ - y 2)⁻¹)
      ((-((‖x‖ - x 2) ^ 2)⁻¹) • innerSL ℝ (radialUnit x - unitZ)) x := by
  have hx : x ≠ 0 := norm_pos_iff.mp (norm_pos_of_cylindricalRadius_ne_zero hρ)
  have hzeta : 0 < ‖x‖ - x 2 := norm_sub_z_pos_of_cylindricalRadius_ne_zero hρ
  exact ((hasDerivAt_inv hzeta.ne').comp_hasFDerivAt x (hasFDerivAt_norm_sub_z hx)).congr_fderiv (by
    ext v; simp only [smul_apply, smul_eq_mul])

private lemma hasFDerivAt_div_k_norm_sub_z (c : ℝ) {k : ℝ} (hk : k ≠ 0) {x : Vec3}
    (hρ : cylindricalRadius x ≠ 0) :
    HasFDerivAt (fun y : Vec3 ↦ c / (k * (‖y‖ - y 2)))
      (innerSL ℝ ((-(c / (k * (‖x‖ - x 2) ^ 2))) • (radialUnit x - unitZ))) x := by
  have hzeta : 0 < ‖x‖ - x 2 := norm_sub_z_pos_of_cylindricalRadius_ne_zero hρ
  refine (((hasFDerivAt_inv_norm_sub_z hρ).const_mul (c / k)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [div_mul_eq_div_div, div_eq_mul_inv])).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  field_simp [hk, hzeta.ne']

private lemma hasFDerivAt_log_mul_norm_sub_z {k : ℝ} (hk : 0 < k) (γ : ℝ) {x : Vec3}
    (hρ : cylindricalRadius x ≠ 0) :
    HasFDerivAt (fun y : Vec3 ↦ γ * Real.log (k * (‖y‖ - y 2)))
      (innerSL ℝ ((γ / (‖x‖ - x 2)) • (radialUnit x - unitZ))) x := by
  have hx : x ≠ 0 := norm_pos_iff.mp (norm_pos_of_cylindricalRadius_ne_zero hρ)
  have hzeta : 0 < ‖x‖ - x 2 := norm_sub_z_pos_of_cylindricalRadius_ne_zero hρ
  have hlin : HasFDerivAt (fun y : Vec3 ↦ k * (‖y‖ - y 2))
      (k • innerSL ℝ (radialUnit x - unitZ)) x :=
    (hasFDerivAt_norm_sub_z hx).const_mul k
  have hlog : HasFDerivAt (fun y : Vec3 ↦ Real.log (k * (‖y‖ - y 2)))
      ((k * (‖x‖ - x 2))⁻¹ • (k • innerSL ℝ (radialUnit x - unitZ))) x :=
    hlin.log (mul_pos hk hzeta).ne'
  refine (hlog.const_mul γ).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  field_simp [hk.ne', hzeta.ne']

private lemma star_cexp_I_mul_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj',
    show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  norm_num

private lemma probCurrent_real_mul_const_cexp (hbar m : ℝ) {a : Vec3 → ℝ} {c : ℂ} (hc : ‖c‖ = 1)
    {φ : Vec3 → ℝ} {w x : Vec3} (ha : DifferentiableAt ℝ a x)
    (hφ : HasFDerivAt φ (innerSL ℝ w) x) :
    probCurrent hbar m
        (fun y ↦ (a y : ℂ) * c * Complex.exp (Complex.I * (φ y : ℂ))) x =
      ((hbar / m) * a x ^ 2) • w := by
  let g : Vec3 → ℂ := fun y ↦ (a y : ℂ) * c
  have hg_fd : HasFDerivAt g (c • (Complex.ofRealCLM.comp (fderiv ℝ a x))) x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt).mul_const c).congr_fderiv (by
      ext v; simp [smul_eq_mul])
  have hprod : HasFDerivAt (fun y ↦ g y * Complex.exp (Complex.I * (φ y : ℂ)))
      (g x • (Complex.exp (Complex.I * (φ x : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ w)))) +
        Complex.exp (Complex.I * (φ x : ℂ)) • (c • (Complex.ofRealCLM.comp (fderiv ℝ a x)))) x :=
    hg_fd.mul (((Complex.ofRealCLM.hasFDerivAt.comp x hφ).const_mul Complex.I).cexp)
  have hc_sq : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', hc]; norm_num
  ext i
  rw [probCurrent_apply, hprod.fderiv, PiLp.smul_apply, smul_eq_mul]
  simp only [g, add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, Complex.ofRealCLM_apply,
    smul_eq_mul]
  set da : ℝ := fderiv ℝ a x (EuclideanSpace.single i 1)
  have hkey : star ((a x : ℂ) * c * Complex.exp (Complex.I * (φ x : ℂ))) *
      ((a x : ℂ) * c * (Complex.exp (Complex.I * (φ x : ℂ)) * (Complex.I * (w i : ℂ))) +
        Complex.exp (Complex.I * (φ x : ℂ)) * (c * (da : ℂ))) =
      ((a x * da : ℝ) : ℂ) + Complex.I * ((a x ^ 2 * w i : ℝ) : ℂ) := by
    rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    push_cast
    linear_combination
      ((a x : ℂ) * (da : ℂ) * (star c * c) +
        Complex.I * (a x : ℂ) ^ 2 * (w i : ℂ) * (star c * c)) *
        star_cexp_I_mul_ofReal (φ x) +
      ((a x : ℂ) * (da : ℂ) + Complex.I * (a x : ℂ) ^ 2 * (w i : ℂ)) * hc_sq
  rw [hkey]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul]
  ring

private lemma interferenceCurrent_real_cexp_mul_real_cexp (hbar m : ℝ)
    {a b φ₁ Φ₂ : Vec3 → ℝ} {u_a u_b w₁ w₂ x : Vec3}
    (ha : HasFDerivAt a (innerSL ℝ u_a) x)
    (hb : HasFDerivAt b (innerSL ℝ u_b) x)
    (hφ₁ : HasFDerivAt φ₁ (innerSL ℝ w₁) x)
    (hΦ₂ : HasFDerivAt Φ₂ (innerSL ℝ w₂) x) :
    interferenceCurrent hbar m
        (fun y ↦ (a y : ℂ) * Complex.exp (Complex.I * (φ₁ y : ℂ)))
        (fun y ↦ (b y : ℂ) * Complex.exp (Complex.I * (Φ₂ y : ℂ))) x =
      (hbar / m) •
        ((a x * b x * Real.cos (Φ₂ x - φ₁ x)) • (w₁ + w₂) +
          Real.sin (Φ₂ x - φ₁ x) • (a x • u_b - b x • u_a)) := by
  have hd₁ : HasFDerivAt (fun y ↦ (a y : ℂ) * Complex.exp (Complex.I * (φ₁ y : ℂ)))
      ((a x : ℂ) • (Complex.exp (Complex.I * (φ₁ x : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ w₁)))) +
        Complex.exp (Complex.I * (φ₁ x : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ u_a))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x ha).mul
      (((Complex.ofRealCLM.hasFDerivAt.comp x hφ₁).const_mul Complex.I).cexp)
  have hd₂ : HasFDerivAt (fun y ↦ (b y : ℂ) * Complex.exp (Complex.I * (Φ₂ y : ℂ)))
      ((b x : ℂ) • (Complex.exp (Complex.I * (Φ₂ x : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ w₂)))) +
        Complex.exp (Complex.I * (Φ₂ x : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ u_b))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hb).mul
      (((Complex.ofRealCLM.hasFDerivAt.comp x hΦ₂).const_mul Complex.I).cexp)
  ext i
  rw [interferenceCurrent_apply, hd₁.fderiv, hd₂.fderiv]
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul, Complex.ofRealCLM_apply, smul_eq_mul, star_mul]
  set ΔΦ : ℝ := Φ₂ x - φ₁ x
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hexp_pos : star (Complex.exp (Complex.I * (φ₁ x : ℂ))) *
      Complex.exp (Complex.I * (Φ₂ x : ℂ)) =
      (Real.cos ΔΦ : ℂ) + Complex.I * (Real.sin ΔΦ : ℂ) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, show -Complex.I * (φ₁ x : ℂ) + Complex.I * (Φ₂ x : ℂ) =
        ((ΔΦ : ℝ) : ℂ) * Complex.I by dsimp only [ΔΦ]; push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hexp_neg : star (Complex.exp (Complex.I * (Φ₂ x : ℂ))) *
      Complex.exp (Complex.I * (φ₁ x : ℂ)) =
      (Real.cos ΔΦ : ℂ) - Complex.I * (Real.sin ΔΦ : ℂ) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, show -Complex.I * (Φ₂ x : ℂ) + Complex.I * (φ₁ x : ℂ) =
        ((-ΔΦ : ℝ) : ℂ) * Complex.I by dsimp only [ΔΦ]; push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]; ring
  set e₁ : ℂ := Complex.exp (Complex.I * (φ₁ x : ℂ))
  set e₂ : ℂ := Complex.exp (Complex.I * (Φ₂ x : ℂ))
  have hcomb : star e₁ * star (a x : ℂ) *
        ((b x : ℂ) * (e₂ * (Complex.I * (w₂ i : ℂ))) + e₂ * (u_b i : ℂ)) +
      star e₂ * star (b x : ℂ) *
        ((a x : ℂ) * (e₁ * (Complex.I * (w₁ i : ℂ))) + e₁ * (u_a i : ℂ)) =
      (a x : ℂ) * ((b x : ℂ) * Complex.I * (w₂ i : ℂ) + (u_b i : ℂ)) * (star e₁ * e₂) +
        (b x : ℂ) * ((a x : ℂ) * Complex.I * (w₁ i : ℂ) + (u_a i : ℂ)) * (star e₂ * e₁) := by
    rw [hstar_real (a x), hstar_real (b x)]; ring
  rw [hcomb, hexp_pos, hexp_neg]
  have halg : (a x : ℂ) * ((b x : ℂ) * Complex.I * (w₂ i : ℂ) + (u_b i : ℂ)) *
        ((Real.cos ΔΦ : ℂ) + Complex.I * (Real.sin ΔΦ : ℂ)) +
      (b x : ℂ) * ((a x : ℂ) * Complex.I * (w₁ i : ℂ) + (u_a i : ℂ)) *
        ((Real.cos ΔΦ : ℂ) - Complex.I * (Real.sin ΔΦ : ℂ)) =
      (((a x * u_b i + b x * u_a i) * Real.cos ΔΦ +
        a x * b x * (w₁ i - w₂ i) * Real.sin ΔΦ : ℝ) : ℂ) +
      Complex.I * ((a x * b x * Real.cos ΔΦ * (w₁ i + w₂ i) +
        Real.sin ΔΦ * (a x * u_b i - b x * u_a i) : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [halg]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, zero_add]

/-! ### 2. Distorted Plane-Wave and Distorted Scattered-Wave Currents -/

/-- Exact three-dimensional probability current of the logarithmically distorted incoming plane wave
off the beam axis ($k > 0$, $\rho_\perp(x) \neq 0$), decomposed along the orthonormal spherical
vectors $\mathbf{e}_r(x)$ and $\mathbf{e}_\theta(x)$. -/
theorem probCurrent_distortedPlaneWave3D (hbar m : ℝ) {k : ℝ} (hk : 0 < k) (γ : ℝ) {x : Vec3}
    (hρ : cylindricalRadius x ≠ 0) :
    probCurrent hbar m (distortedPlaneWave3D k γ) x =
      (hbar * k / m) •
        (((x 2 / ‖x‖ + γ / (k * ‖x‖)) • radialUnit x) -
          ((cylindricalRadius x / ‖x‖ -
            (γ / (k * ‖x‖)) * (cylindricalRadius x / (‖x‖ - x 2))) • polarUnit x)) := by
  have hx : ‖x‖ ≠ 0 := (norm_pos_of_cylindricalRadius_ne_zero hρ).ne'
  have hzeta : ‖x‖ - x 2 ≠ 0 := (norm_sub_z_pos_of_cylindricalRadius_ne_zero hρ).ne'
  have hφ : HasFDerivAt (fun y : Vec3 ↦ k * y 2 + γ * Real.log (k * (‖y‖ - y 2)))
      (innerSL ℝ (k • unitZ + (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ))) x :=
    (((hasFDerivAt_z_coord x).const_mul k).add
      (hasFDerivAt_log_mul_norm_sub_z hk γ hρ)).congr_fderiv (by
        ext v; simp)
  have hfun : distortedPlaneWave3D k γ = fun y : Vec3 ↦
      ((1 : ℝ) : ℂ) * (1 : ℂ) *
        Complex.exp (Complex.I * ((k * y 2 + γ * Real.log (k * (‖y‖ - y 2)) : ℝ) : ℂ)) :=
    funext fun y ↦ by rw [distortedPlaneWave3D_def]; simp
  rw [hfun, probCurrent_real_mul_const_cexp hbar m norm_one (differentiableAt_const 1) hφ,
    one_pow, mul_one, radialUnit_sub_unitZ_eq hρ, unitZ_eq_radialUnit_sub_polarUnit hρ]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hk.ne', hx, hzeta]
  ring

/-- Spherical-coordinate form of the probability current of `distortedPlaneWave3D` at polar angle
$\theta \in (0, \pi)$ when $x_3 = \|x\|\cos\theta$ and $\rho_\perp(x) = \|x\|\sin\theta$. -/
theorem probCurrent_distortedPlaneWave3D_spherical (hbar m : ℝ) {k : ℝ} (hk : 0 < k) (γ : ℝ)
    {x : Vec3} (hx : x ≠ 0) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hx2 : x 2 = ‖x‖ * Real.cos θ)
    (hρ_eq : cylindricalRadius x = ‖x‖ * Real.sin θ) :
    probCurrent hbar m (distortedPlaneWave3D k γ) x =
      (hbar * k / m) •
        (((Real.cos θ + γ / (k * ‖x‖)) • radialUnit x) -
          ((Real.sin θ -
            (γ / (k * ‖x‖)) * (Real.sin θ / (1 - Real.cos θ))) • polarUnit x)) := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hρ : cylindricalRadius x ≠ 0 := by
    rw [hρ_eq]; exact mul_ne_zero hxn hsin.ne'
  have h1c : 1 - Real.cos θ ≠ 0 := by
    have hlt : Real.cos θ < 1 := by
      have h := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_pos_of_pos hsin, Real.cos_le_one θ]
    linarith
  rw [probCurrent_distortedPlaneWave3D hbar m hk γ hρ, hx2, hρ_eq,
    show ‖x‖ - ‖x‖ * Real.cos θ = ‖x‖ * (1 - Real.cos θ) by ring]
  congr 2
  · congr 1; field_simp [hxn]
  · congr 1; field_simp [hxn, h1c]

/-- Exact squared norm of the probability current of `distortedPlaneWave3D` off the beam axis,
exhibiting the $-2\gamma / (k\|x\|)$ subleading correction and the
$2\gamma^2 / (k^2\|x\|(\|x\|-x_3))$ quadratic term. -/
theorem norm_sq_probCurrent_distortedPlaneWave3D (hbar m : ℝ) {k : ℝ} (hk : 0 < k) (γ : ℝ)
    {x : Vec3} (hρ : cylindricalRadius x ≠ 0) :
    ‖probCurrent hbar m (distortedPlaneWave3D k γ) x‖ ^ 2 =
      (hbar * k / m) ^ 2 *
        (1 - 2 * γ / (k * ‖x‖) + 2 * γ ^ 2 / (k ^ 2 * ‖x‖ * (‖x‖ - x 2))) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_of_cylindricalRadius_ne_zero hρ
  have hx : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hzeta : 0 < ‖x‖ - x 2 := norm_sub_z_pos_of_cylindricalRadius_ne_zero hρ
  rw [probCurrent_distortedPlaneWave3D hbar m hk γ hρ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  rw [norm_sub_sq_real, norm_smul, norm_smul, norm_radialUnit hx, norm_polarUnit hρ, mul_one,
    mul_one, real_inner_smul_left, real_inner_smul_right, inner_radialUnit_polarUnit, mul_zero,
    mul_zero, mul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hnorm_sq := norm_sq_eq_cylindricalRadius_sq_add x
  field_simp [hk.ne', hx_pos.ne', hzeta.ne']
  nlinarith

/-- Along any off-axis unit ray $r \mathbf{u}$ ($\|\mathbf{u}\| = 1$,
$\rho_\perp(\mathbf{u}) \neq 0$), the magnitude of the distorted incoming plane-wave current
approaches $\hbar k / m$ with an $\mathcal{O}(1 / r)$ tail as $r \to +\infty$. -/
theorem isBigO_norm_probCurrent_distortedPlaneWave3D_sub {hbar m k : ℝ}
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : 0 < k) (γ : ℝ) {u : Vec3}
    (hu_norm : ‖u‖ = 1) (hu_ρ : cylindricalRadius u ≠ 0) :
    (fun r : ℝ ↦ ‖probCurrent hbar m (distortedPlaneWave3D k γ) (r • u)‖ - hbar * k / m)
      =O[atTop] fun r : ℝ ↦ 1 / r := by
  let J₀ : ℝ := hbar * k / m
  have hJ₀ : 0 < J₀ := div_pos (mul_pos hhbar hk) hm
  have hu_zeta : 0 < 1 - u 2 := by
    simpa [hu_norm] using norm_sub_z_pos_of_cylindricalRadius_ne_zero hu_ρ
  let C : ℝ := J₀ * (2 * |γ| / k + 2 * γ ^ 2 / (k ^ 2 * (1 - u 2)))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hru_ρ : cylindricalRadius (r • u) ≠ 0 := by
    intro h0
    have hsq := sq_cylindricalRadius (r • u)
    simp only [PiLp.smul_apply, smul_eq_mul] at hsq
    have hsum : r ^ 2 * cylindricalRadius u ^ 2 = 0 := by
      rw [sq_cylindricalRadius]; nlinarith [h0]
    exact mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hu_ρ) hsum
  have hru_norm : ‖r • u‖ = r := by rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr.le]
  have hsq := norm_sq_probCurrent_distortedPlaneWave3D hbar m hk γ hru_ρ
  rw [hru_norm, show (r • u) 2 = r * u 2 by simp,
    show r - r * u 2 = r * (1 - u 2) by ring] at hsq
  set Jr : ℝ := ‖probCurrent hbar m (distortedPlaneWave3D k γ) (r • u)‖
  have hJr_nn : 0 ≤ Jr := norm_nonneg _
  have hdiff_sq : Jr ^ 2 - J₀ ^ 2 =
      J₀ ^ 2 * (-(2 * γ / (k * r)) + 2 * γ ^ 2 / (k ^ 2 * r * (r * (1 - u 2)))) := by
    dsimp only [J₀]; linarith [hsq]
  have hprod_le : |Jr - J₀| * J₀ ≤ |Jr ^ 2 - J₀ ^ 2| := by
    have hsum_pos : J₀ ≤ Jr + J₀ := by linarith
    calc |Jr - J₀| * J₀ ≤ |Jr - J₀| * (Jr + J₀) :=
          mul_le_mul_of_nonneg_left hsum_pos (abs_nonneg _)
      _ = |(Jr - J₀) * (Jr + J₀)| := by
          rw [abs_mul, abs_of_pos (lt_of_lt_of_le hJ₀ hsum_pos)]
      _ = |Jr ^ 2 - J₀ ^ 2| := by ring_nf
  have hr_inv_sq : 1 / r ^ 2 ≤ 1 / r := by
    rw [one_div_le_one_div (pow_pos hr 2) hr]; nlinarith
  have htail_le : |-(2 * γ / (k * r)) + 2 * γ ^ 2 / (k ^ 2 * r * (r * (1 - u 2)))| ≤
      (2 * |γ| / k + 2 * γ ^ 2 / (k ^ 2 * (1 - u 2))) * (1 / r) := by
    refine (abs_add_le _ _).trans ?_
    have h1 : |-(2 * γ / (k * r))| = (2 * |γ| / k) * (1 / r) := by
      rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hk,
        abs_of_pos hr]; ring
    have h2 : |2 * γ ^ 2 / (k ^ 2 * r * (r * (1 - u 2)))| ≤
        (2 * γ ^ 2 / (k ^ 2 * (1 - u 2))) * (1 / r) := by
      rw [abs_of_nonneg (by positivity),
        show 2 * γ ^ 2 / (k ^ 2 * r * (r * (1 - u 2))) =
          (2 * γ ^ 2 / (k ^ 2 * (1 - u 2))) * (1 / r ^ 2) by field_simp [hk.ne', hr.ne']]
      exact mul_le_mul_of_nonneg_left hr_inv_sq (by positivity)
    linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / r)]
  have hdiv :
      |Jr - J₀| ≤ J₀ * |-(2 * γ / (k * r)) + 2 * γ ^ 2 / (k ^ 2 * r * (r * (1 - u 2)))| := by
    rw [hdiff_sq, abs_mul, abs_of_pos (sq_pos_of_pos hJ₀)] at hprod_le
    nlinarith
  exact hdiv.trans ((mul_le_mul_of_nonneg_left htail_le hJ₀.le).trans_eq (by dsimp [C]; ring))

/-- Along any off-axis unit ray $r \mathbf{u}$, $\|\mathbf{J}[\psi_{\mathrm{in}}](r \mathbf{u})\|$
converges to $\hbar k / m$ as $r \to +\infty$. -/
theorem tendsto_norm_probCurrent_distortedPlaneWave3D_ray {hbar m k : ℝ}
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : 0 < k) (γ : ℝ) {u : Vec3}
    (hu_norm : ‖u‖ = 1) (hu_ρ : cylindricalRadius u ≠ 0) :
    Tendsto (fun r : ℝ ↦ ‖probCurrent hbar m (distortedPlaneWave3D k γ) (r • u)‖)
      atTop (𝓝 (hbar * k / m)) := by
  have h1r : Tendsto (fun r : ℝ ↦ 1 / r) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hsub : Tendsto
      (fun r : ℝ ↦ ‖probCurrent hbar m (distortedPlaneWave3D k γ) (r • u)‖ - hbar * k / m)
      atTop (𝓝 0) :=
    (isBigO_norm_probCurrent_distortedPlaneWave3D_sub hhbar hm hk γ hu_norm hu_ρ).trans_tendsto
      h1r
  simpa using hsub.add_const (hbar * k / m)

/-- Exact three-dimensional probability current of the distorted outgoing spherical Coulomb
scattered wave `distortedScatteredWave3D` off the beam axis ($k > 0$, $\rho_\perp(x) \neq 0$). -/
theorem probCurrent_distortedScatteredWave3D (hbar m : ℝ) {k : ℝ} (hk : 0 < k) (γ : ℝ) {x : Vec3}
    (hρ : cylindricalRadius x ≠ 0) :
    probCurrent hbar m (distortedScatteredWave3D k γ) x =
      ((hbar * k / m) * (γ / (k * (‖x‖ - x 2))) ^ 2) •
        (((1 - γ / (k * ‖x‖)) • radialUnit x) -
          (((γ / (k * ‖x‖)) * (cylindricalRadius x / (‖x‖ - x 2))) • polarUnit x)) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_of_cylindricalRadius_ne_zero hρ
  have hx : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hzeta_pos : 0 < ‖x‖ - x 2 := norm_sub_z_pos_of_cylindricalRadius_ne_zero hρ
  have ha : DifferentiableAt ℝ (fun y : Vec3 ↦ -(γ / (k * (‖y‖ - y 2)))) x :=
    ((hasFDerivAt_div_k_norm_sub_z (-γ) hk.ne' hρ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [neg_div])).differentiableAt
  have hφ : HasFDerivAt (fun y : Vec3 ↦ k * ‖y‖ - γ * Real.log (k * (‖y‖ - y 2)))
      (innerSL ℝ (k • radialUnit x - (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ))) x :=
    (((hasFDerivAt_norm_vec3 hx).const_mul k).sub
      (hasFDerivAt_log_mul_norm_sub_z hk γ hρ)).congr_fderiv (by
        ext v; simp)
  have hfun : distortedScatteredWave3D k γ = fun y : Vec3 ↦
      ((-(γ / (k * (‖y‖ - y 2))) : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
        Complex.exp (Complex.I * ((k * ‖y‖ - γ * Real.log (k * (‖y‖ - y 2)) : ℝ) : ℂ)) :=
    funext fun y ↦ by rw [distortedScatteredWave3D_def, Complex.ofReal_neg]
  rw [hfun, probCurrent_real_mul_const_cexp hbar m (norm_coulombPhaseFactor 0 γ) ha hφ,
    neg_sq, radialUnit_sub_unitZ_eq hρ]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [hk.ne', hx_pos.ne', hzeta_pos.ne']
  ring

/-- Radial projection of the distorted outgoing scattered-wave probability current off the beam
axis when $x_3 = \|x\|\cos\theta$, yielding $(\hbar k / m) (d\sigma_{\mathrm{R}}/d\Omega / \|x\|^2)
(1 - \gamma / (k\|x\|))$. -/
theorem inner_probCurrent_distortedScatteredWave3D_radialUnit (hbar m : ℝ) {k : ℝ} (hk : 0 < k)
    (γ : ℝ) {x : Vec3} (hρ : cylindricalRadius x ≠ 0) {θ : ℝ} (hx2 : x 2 = ‖x‖ * Real.cos θ) :
    inner ℝ (probCurrent hbar m (distortedScatteredWave3D k γ) x) (radialUnit x) =
      (hbar * k / m) * (rutherfordCrossSection k γ θ / ‖x‖ ^ 2) * (1 - γ / (k * ‖x‖)) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_of_cylindricalRadius_ne_zero hρ
  have hx : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hzeta_pos : 0 < ‖x‖ - x 2 := norm_sub_z_pos_of_cylindricalRadius_ne_zero hρ
  have hang_eq : ‖x‖ - x 2 = ‖x‖ * (2 * Real.sin (θ / 2) ^ 2) := by
    rw [hx2, show ‖x‖ - ‖x‖ * Real.cos θ = ‖x‖ * angularVar θ by rw [angularVar_def]; ring,
      angularVar_eq_two_mul_sin_sq]
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    intro h0; rw [h0] at hang_eq; simp at hang_eq; linarith [hzeta_pos]
  rw [probCurrent_distortedScatteredWave3D hbar m hk γ hρ, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_radialUnit hx,
    one_pow, mul_one, real_inner_comm (radialUnit x) (polarUnit x), inner_radialUnit_polarUnit,
    mul_zero, sub_zero, hang_eq, rutherfordCrossSection_def]
  field_simp [hk.ne', hx_pos.ne', hsin_ne]
  ring

private lemma cylindricalRadius_ne_zero_of_unit_cos {u : Vec3} {θ : ℝ} (hu_norm : ‖u‖ = 1)
    (hu2 : u 2 = Real.cos θ) (hθ : θ ∈ Ioo 0 π) :
    cylindricalRadius u ≠ 0 := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsq := norm_sq_eq_cylindricalRadius_sq_add u
  rw [hu_norm, one_pow, hu2] at hsq
  have hρ2 : cylindricalRadius u ^ 2 = Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  intro h0; rw [h0] at hρ2; nlinarith [sq_pos_of_pos hsin]

private lemma smul_cylindricalRadius_ne_zero {r : ℝ} (hr : 0 < r) {u : Vec3}
    (hu_ρ : cylindricalRadius u ≠ 0) :
    cylindricalRadius (r • u) ≠ 0 := by
  intro h0
  have hsq := sq_cylindricalRadius (r • u)
  simp only [PiLp.smul_apply, smul_eq_mul] at hsq
  have hsum : r ^ 2 * cylindricalRadius u ^ 2 = 0 := by
    rw [sq_cylindricalRadius]; nlinarith [h0]
  exact mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hu_ρ) hsum

/-- Normalized radial scattered-flux ratio along $r\mathbf{u}$ ($\theta \in (0, \pi)$) relative to
the incident plane-wave flux approaches `rutherfordCrossSection k γ θ`
($= \|f_{\mathrm{R}}(\theta)\|^2$) with an $\mathcal{O}(1 / r)$ remainder as $r \to +\infty$. -/
theorem isBigO_distortedScatteredFluxRatio_sub_rutherfordCrossSection {hbar m k : ℝ}
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : 0 < k) (γ : ℝ) {u : Vec3} {θ : ℝ}
    (hu_norm : ‖u‖ = 1) (hu2 : u 2 = Real.cos θ) (hθ : θ ∈ Ioo 0 π) :
    (fun r : ℝ ↦
        inner ℝ (probCurrent hbar m (distortedScatteredWave3D k γ) (r • u))
            (radialUnit (r • u)) * (k * ‖r • u‖) ^ 2 /
          (k ^ 2 * ‖probCurrent hbar m (incidentPlaneWave3D k) (r • u)‖) -
        rutherfordCrossSection k γ θ)
      =O[atTop] fun r : ℝ ↦ 1 / r := by
  have hu_ρ := cylindricalRadius_ne_zero_of_unit_cos hu_norm hu2 hθ
  refine ((Asymptotics.isBigO_refl (fun r : ℝ ↦ 1 / r) atTop).const_mul_left
    (-(rutherfordCrossSection k γ θ * γ / k))).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
  have hru_norm : ‖r • u‖ = r := by rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr.le]
  have hru2 : (r • u) 2 = ‖r • u‖ * Real.cos θ := by
    rw [hru_norm, PiLp.smul_apply, smul_eq_mul, hu2]
  rw [inner_probCurrent_distortedScatteredWave3D_radialUnit hbar m hk γ
      (smul_cylindricalRadius_ne_zero hr hu_ρ) hru2,
    norm_probCurrent_incidentPlaneWave3D hhbar.le hm hk.le (r • u), hru_norm]
  field_simp [hhbar.ne', hm.ne', hk.ne', hr.ne']
  ring

/-- Convergence of the normalized radial scattered-flux ratio of `distortedScatteredWave3D` to
`‖rutherfordAmplitude k γ θ‖ ^ 2` as $r \to +\infty$. -/
theorem tendsto_distortedScatteredFluxRatio_rutherfordCrossSection {hbar m k : ℝ}
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : 0 < k) (γ : ℝ) {u : Vec3} {θ : ℝ}
    (hu_norm : ‖u‖ = 1) (hu2 : u 2 = Real.cos θ) (hθ : θ ∈ Ioo 0 π) :
    Tendsto (fun r : ℝ ↦
        inner ℝ (probCurrent hbar m (distortedScatteredWave3D k γ) (r • u))
            (radialUnit (r • u)) * (k * ‖r • u‖) ^ 2 /
          (k ^ 2 * ‖probCurrent hbar m (incidentPlaneWave3D k) (r • u)‖))
      atTop (𝓝 (‖rutherfordAmplitude k γ θ‖ ^ 2)) := by
  rw [norm_sq_rutherfordAmplitude]
  have h1r : Tendsto (fun r : ℝ ↦ 1 / r) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hsub := (isBigO_distortedScatteredFluxRatio_sub_rutherfordCrossSection
    hhbar hm hk γ hu_norm hu2 hθ).trans_tendsto h1r
  simpa using hsub.add_const (rutherfordCrossSection k γ θ)

/-- Normalized radial scattered-flux ratio using the distorted incoming current
`‖probCurrent hbar m (distortedPlaneWave3D k γ) (r • u)‖` in the denominator also recovers
`rutherfordCrossSection k γ θ` with an $\mathcal{O}(1 / r)$ remainder as $r \to +\infty$. -/
theorem isBigO_distortedFluxRatio_sub_rutherfordCrossSection {hbar m k : ℝ}
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : 0 < k) (γ : ℝ) {u : Vec3} {θ : ℝ}
    (hu_norm : ‖u‖ = 1) (hu2 : u 2 = Real.cos θ) (hθ : θ ∈ Ioo 0 π) :
    (fun r : ℝ ↦
        inner ℝ (probCurrent hbar m (distortedScatteredWave3D k γ) (r • u))
            (radialUnit (r • u)) * (k * ‖r • u‖) ^ 2 /
          (k ^ 2 * ‖probCurrent hbar m (distortedPlaneWave3D k γ) (r • u)‖) -
        rutherfordCrossSection k γ θ)
      =O[atTop] fun r : ℝ ↦ 1 / r := by
  have hu_ρ := cylindricalRadius_ne_zero_of_unit_cos hu_norm hu2 hθ
  let J₀ : ℝ := hbar * k / m
  have hJ₀ : 0 < J₀ := div_pos (mul_pos hhbar hk) hm
  let σ : ℝ := rutherfordCrossSection k γ θ
  let Jin : ℝ → ℝ := fun r ↦ ‖probCurrent hbar m (distortedPlaneWave3D k γ) (r • u)‖
  have hJin_lim : Tendsto Jin atTop (𝓝 J₀) :=
    tendsto_norm_probCurrent_distortedPlaneWave3D_ray hhbar hm hk γ hu_norm hu_ρ
  have hJin_ge : ∀ᶠ r in atTop, J₀ / 2 ≤ Jin r :=
    hJin_lim.eventually (le_mem_nhds (half_lt_self hJ₀))
  have hJin_O : (fun r : ℝ ↦ Jin r - J₀) =O[atTop] fun r : ℝ ↦ 1 / r :=
    isBigO_norm_probCurrent_distortedPlaneWave3D_sub hhbar hm hk γ hu_norm hu_ρ
  have hnum_O : (fun r : ℝ ↦ σ * (-J₀ * (γ / (k * r)) - (Jin r - J₀)))
      =O[atTop] fun r : ℝ ↦ 1 / r := by
    have h1 : (fun r : ℝ ↦ -J₀ * (γ / (k * r))) =O[atTop] fun r : ℝ ↦ 1 / r :=
      ((Asymptotics.isBigO_refl (fun r : ℝ ↦ 1 / r) atTop).const_mul_left (-J₀ * γ / k)).congr'
        (Filter.Eventually.of_forall fun r ↦ by ring) EventuallyEq.rfl
    exact (h1.sub hJin_O).const_mul_left σ
  have hinv_O : (fun r : ℝ ↦ (Jin r)⁻¹) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨(J₀ / 2)⁻¹, ?_⟩
    filter_upwards [hJin_ge] with r hr_ge
    have hpos : 0 < Jin r := lt_of_lt_of_le (half_pos hJ₀) hr_ge
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), Real.norm_eq_abs, abs_one, mul_one]
    exact inv_anti₀ (half_pos hJ₀) hr_ge
  refine ((hnum_O.mul hinv_O).congr' ?_ (Filter.Eventually.of_forall fun r ↦ by ring))
  filter_upwards [Ioi_mem_atTop (0 : ℝ), hJin_ge] with r (hr : 0 < r) hr_ge
  have hJin_ne : Jin r ≠ 0 := (lt_of_lt_of_le (half_pos hJ₀) hr_ge).ne'
  have hru_norm : ‖r • u‖ = r := by rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr.le]
  have hru2 : (r • u) 2 = ‖r • u‖ * Real.cos θ := by
    rw [hru_norm, PiLp.smul_apply, smul_eq_mul, hu2]
  dsimp only [Jin, σ, J₀] at hJin_ne ⊢
  rw [inner_probCurrent_distortedScatteredWave3D_radialUnit hbar m hk γ
      (smul_cylindricalRadius_ne_zero hr hu_ρ) hru2, hru_norm]
  field_simp [hhbar.ne', hm.ne', hk.ne', hr.ne', hJin_ne]
  ring

/-- Convergence of the normalized radial scattered-flux ratio with the distorted incoming current
in the denominator to `‖rutherfordAmplitude k γ θ‖ ^ 2` as $r \to +\infty$. -/
theorem tendsto_distortedFluxRatio_rutherfordCrossSection {hbar m k : ℝ}
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : 0 < k) (γ : ℝ) {u : Vec3} {θ : ℝ}
    (hu_norm : ‖u‖ = 1) (hu2 : u 2 = Real.cos θ) (hθ : θ ∈ Ioo 0 π) :
    Tendsto (fun r : ℝ ↦
        inner ℝ (probCurrent hbar m (distortedScatteredWave3D k γ) (r • u))
            (radialUnit (r • u)) * (k * ‖r • u‖) ^ 2 /
          (k ^ 2 * ‖probCurrent hbar m (distortedPlaneWave3D k γ) (r • u)‖))
      atTop (𝓝 (‖rutherfordAmplitude k γ θ‖ ^ 2)) := by
  rw [norm_sq_rutherfordAmplitude]
  have h1r : Tendsto (fun r : ℝ ↦ 1 / r) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hsub := (isBigO_distortedFluxRatio_sub_rutherfordCrossSection
    hhbar hm hk γ hu_norm hu2 hθ).trans_tendsto h1r
  simpa using hsub.add_const (rutherfordCrossSection k γ θ)

/-! ### 3. Bilinear Interference Decomposition, Radial Interference, and Detector Averaging -/

/-- Exact bilinear decomposition of the quantum probability current of a superposition
$\psi_1 + \psi_2$ into $\mathbf{J}[\psi_1] + \mathbf{J}[\psi_2] +
\mathbf{J}_\times[\psi_1, \psi_2]$. -/
theorem probCurrent_add (hbar m : ℝ) {ψ₁ ψ₂ : Vec3 → ℂ} {x : Vec3}
    (h₁ : DifferentiableAt ℝ ψ₁ x) (h₂ : DifferentiableAt ℝ ψ₂ x) :
    probCurrent hbar m (fun y ↦ ψ₁ y + ψ₂ y) x =
      probCurrent hbar m ψ₁ x + probCurrent hbar m ψ₂ x + interferenceCurrent hbar m ψ₁ ψ₂ x := by
  have hfd : fderiv ℝ (fun y ↦ ψ₁ y + ψ₂ y) x = fderiv ℝ ψ₁ x + fderiv ℝ ψ₂ x :=
    (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
  ext i
  rw [probCurrent_apply, hfd, PiLp.add_apply, PiLp.add_apply, probCurrent_apply,
    probCurrent_apply, interferenceCurrent_apply, add_apply, star_add]
  set d₁ := fderiv ℝ ψ₁ x (EuclideanSpace.single i 1)
  set d₂ := fderiv ℝ ψ₂ x (EuclideanSpace.single i 1)
  rw [show (star (ψ₁ x) + star (ψ₂ x)) * (d₁ + d₂) =
      star (ψ₁ x) * d₁ + star (ψ₂ x) * d₂ + (star (ψ₁ x) * d₂ + star (ψ₂ x) * d₁) by ring,
    Complex.add_im, Complex.add_im]
  ring

/-- Symmetry of the bilinear interference current:
$\mathbf{J}_\times[\psi_1, \psi_2] = \mathbf{J}_\times[\psi_2, \psi_1]$. -/
theorem interferenceCurrent_comm (hbar m : ℝ) (ψ₁ ψ₂ : Vec3 → ℂ) (x : Vec3) :
    interferenceCurrent hbar m ψ₁ ψ₂ x = interferenceCurrent hbar m ψ₂ ψ₁ x := by
  ext i
  rw [interferenceCurrent_apply, interferenceCurrent_apply, add_comm]

/-- Bilinear decomposition of the quantum probability current of a difference $\psi_1 - \psi_2$:
$\mathbf{J}[\psi_1 - \psi_2] = \mathbf{J}[\psi_1] + \mathbf{J}[\psi_2] -
\mathbf{J}_\times[\psi_1, \psi_2]$. -/
theorem probCurrent_sub (hbar m : ℝ) {ψ₁ ψ₂ : Vec3 → ℂ} {x : Vec3}
    (h₁ : DifferentiableAt ℝ ψ₁ x) (h₂ : DifferentiableAt ℝ ψ₂ x) :
    probCurrent hbar m (fun y ↦ ψ₁ y - ψ₂ y) x =
      probCurrent hbar m ψ₁ x + probCurrent hbar m ψ₂ x - interferenceCurrent hbar m ψ₁ ψ₂ x := by
  have hfd : fderiv ℝ (fun y ↦ ψ₁ y - ψ₂ y) x = fderiv ℝ ψ₁ x - fderiv ℝ ψ₂ x :=
    (h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv
  ext i
  rw [probCurrent_apply, hfd, PiLp.sub_apply, PiLp.add_apply, probCurrent_apply,
    probCurrent_apply, interferenceCurrent_apply, sub_apply, star_sub]
  set d₁ := fderiv ℝ ψ₁ x (EuclideanSpace.single i 1)
  set d₂ := fderiv ℝ ψ₂ x (EuclideanSpace.single i 1)
  rw [show (star (ψ₁ x) - star (ψ₂ x)) * (d₁ - d₂) =
      star (ψ₁ x) * d₁ + star (ψ₂ x) * d₂ - (star (ψ₁ x) * d₂ + star (ψ₂ x) * d₁) by ring,
    Complex.sub_im, Complex.add_im]
  ring

/-- Non-vanishing interference between an incident plane wave and a nonzero constant-amplitude
outgoing spherical wave: for any $\hbar, m, k > 0$ and $c \neq 0$, there exists an off-axis point
$x \in \mathbb{R}^3$ where $\mathbf{J}[\psi_{\mathrm{in}} + \psi_{\mathrm{scat}}](x) -
\mathbf{J}[\psi_{\mathrm{in}}](x) \neq \mathbf{J}[\psi_{\mathrm{scat}}](x)$. -/
theorem exists_probCurrent_plane_add_spherical_sub_ne {hbar m k : ℝ}
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : 0 < k) {c : ℂ} (hc : c ≠ 0) :
    ∃ x : Vec3, cylindricalRadius x ≠ 0 ∧
      probCurrent hbar m
          (fun y ↦ incidentPlaneWave3D k y + sphericalScatteredWave3D k (fun _ ↦ c) y) x -
        probCurrent hbar m (incidentPlaneWave3D k) x ≠
      probCurrent hbar m (sphericalScatteredWave3D k (fun _ ↦ c)) x := by
  let e₀ : Vec3 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_2 : e₀ 2 = 0 := by simp [e₀]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have heval : ∀ r : ℝ, 0 < r →
      cylindricalRadius (r • e₀) ≠ 0 ∧
      (interferenceCurrent hbar m (incidentPlaneWave3D k)
          (sphericalScatteredWave3D k (fun _ ↦ c)) (r • e₀)) 2 =
        (hbar * k / (m * r)) * (c.re * Real.cos (k * r) - c.im * Real.sin (k * r)) := by
    intro r hr
    let x : Vec3 := r • e₀
    have hx_norm : ‖x‖ = r := by rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr.le]
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx_norm.symm ▸ hr)
    have hx2 : x 2 = 0 := by simp [x, he₀_2]
    have hρ_ne : cylindricalRadius x ≠ 0 := by
      intro h0
      have hsq := sq_cylindricalRadius x
      rw [h0] at hsq
      have hx0 : x 0 = r := by simp [x, he₀_0]
      rw [hx0] at hsq
      nlinarith [sq_pos_of_pos hr, sq_nonneg (x 1)]
    refine ⟨hρ_ne, ?_⟩
    have hd₁ : HasFDerivAt (incidentPlaneWave3D k)
        ((Complex.exp (Complex.I * ((k * x 2 : ℝ) : ℂ)) * (Complex.I * (k : ℂ))) •
          (Complex.ofRealCLM.comp (innerSL ℝ unitZ))) x := by
      rw [funext (incidentPlaneWave3D_def k)]
      exact (((Complex.ofRealCLM.hasFDerivAt.comp x
        ((hasFDerivAt_z_coord x).const_mul k)).const_mul Complex.I).cexp).congr_fderiv (by
          ext v; simp [smul_eq_mul]; ring)
    have hd₂ : fderiv ℝ (sphericalScatteredWave3D k (fun _ ↦ c)) x (EuclideanSpace.single 2 1) =
        0 := by
      have hnorm_d := hasFDerivAt_norm_vec3 hx_ne
      have h1 : HasFDerivAt (fun y : Vec3 ↦ c * Complex.exp (Complex.I * ((k * ‖y‖ : ℝ) : ℂ)))
          ((c * Complex.exp (Complex.I * ((k * ‖x‖ : ℝ) : ℂ)) * (Complex.I * (k : ℂ))) •
            (Complex.ofRealCLM.comp (innerSL ℝ (radialUnit x)))) x :=
        ((((Complex.ofRealCLM.hasFDerivAt.comp x (hnorm_d.const_mul k)).const_mul
          Complex.I).cexp).const_mul c).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
      have h2 : HasFDerivAt (fun y : Vec3 ↦ ((‖y‖⁻¹ : ℝ) : ℂ))
          ((-((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ (radialUnit x)))) x := by
        have hinv := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx_ne)).comp_hasFDerivAt x hnorm_d
        exact (Complex.ofRealCLM.hasFDerivAt.comp x hinv).congr_fderiv (by
          ext v; simp [smul_eq_mul])
      have hprod : HasFDerivAt (sphericalScatteredWave3D k (fun _ ↦ c))
          ((c * Complex.exp (Complex.I * ((k * ‖x‖ : ℝ) : ℂ))) •
              ((-((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ (radialUnit x)))) +
            ((‖x‖⁻¹ : ℝ) : ℂ) •
              ((c * Complex.exp (Complex.I * ((k * ‖x‖ : ℝ) : ℂ)) * (Complex.I * (k : ℂ))) •
                (Complex.ofRealCLM.comp (innerSL ℝ (radialUnit x))))) x :=
        (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [Pi.mul_apply]
          rw [sphericalScatteredWave3D_def, div_eq_mul_inv, Complex.ofReal_inv])
      have hrad2 : inner ℝ (radialUnit x) (EuclideanSpace.single 2 1) = 0 := by
        simp [EuclideanSpace.inner_single_right, radialUnit_apply, hx2]
      rw [hprod.fderiv]
      simp [hrad2]
    change interferenceCurrent hbar m (incidentPlaneWave3D k)
      (sphericalScatteredWave3D k (fun _ ↦ c)) x 2 = _
    rw [interferenceCurrent_apply, hd₂, mul_zero, zero_add, hd₁.fderiv,
      sphericalScatteredWave3D_def, hx2, hx_norm]
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_unitZ_left,
      Complex.ofRealCLM_apply, smul_eq_mul]
    rw [show ((EuclideanSpace.single (𝕜 := ℝ) 2 (1 : ℝ) : Vec3) 2 : ℂ) = (1 : ℂ) by simp,
      mul_one, star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal,
      show -Complex.I * ((k * r : ℝ) : ℂ) = ((- (k * r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -(Real.sin (k * r) : ℂ) * Complex.I = -(Complex.I * (Real.sin (k * r) : ℂ)) by ring]
    have hre_im : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    conv_lhs => rw [hre_im]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    set cs := Real.cos (k * r)
    set sn := Real.sin (k * r)
    have hcalc : (((cs : ℂ) + -(Complex.I * (sn : ℂ))) * ((c.re : ℂ) + -((c.im : ℂ) * Complex.I)) /
        (r : ℂ) * (Complex.I * (k : ℂ))).im =
        (k / r) * (c.re * cs - c.im * sn) := by
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      rw [div_mul_eq_mul_div, mul_div_assoc, show Complex.I * (k : ℂ) / (r : ℂ) =
        Complex.I * ((k / r : ℝ) : ℂ) by push_cast; ring]
      have hexp : ((cs : ℂ) + -(Complex.I * (sn : ℂ))) *
          ((c.re : ℂ) + -((c.im : ℂ) * Complex.I)) * (Complex.I * ((k / r : ℝ) : ℂ)) =
          (((k / r) * (c.im * cs + c.re * sn) : ℝ) : ℂ) +
            Complex.I * (((k / r) * (c.re * cs - c.im * sn) : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      rw [hexp]
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, zero_add]
    rw [hcalc]; ring
  have hc_or : c.re ≠ 0 ∨ c.im ≠ 0 := by
    by_contra h; push Not at h; exact hc (Complex.ext h.1 h.2)
  have hchoose : ∃ r : ℝ, 0 < r ∧ c.re * Real.cos (k * r) - c.im * Real.sin (k * r) ≠ 0 := by
    rcases hc_or with hre | him
    · refine ⟨π / k, div_pos Real.pi_pos hk, ?_⟩
      rw [mul_div_cancel₀ _ hk.ne', Real.cos_pi, Real.sin_pi]; simp [hre]
    · refine ⟨π / (2 * k), div_pos Real.pi_pos (mul_pos zero_lt_two hk), ?_⟩
      rw [show k * (π / (2 * k)) = π / 2 by field_simp [hk.ne'], Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp [him]
  obtain ⟨r, hr, htrig_ne⟩ := hchoose
  obtain ⟨hρ_ne, hint_eq⟩ := heval r hr
  refine ⟨r • e₀, hρ_ne, ?_⟩
  have hx_ne : r • e₀ ≠ 0 := fun h0 ↦ by
    have hn := congr_arg norm h0
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr.le, norm_zero] at hn
    exact hr.ne' hn
  have hdiff₁ : DifferentiableAt ℝ (incidentPlaneWave3D k) (r • e₀) := by
    rw [funext (incidentPlaneWave3D_def k)]
    exact (((Complex.ofRealCLM.hasFDerivAt.comp (r • e₀)
      ((hasFDerivAt_z_coord (r • e₀)).const_mul k)).const_mul Complex.I).cexp).differentiableAt
  have hdiff₂ : DifferentiableAt ℝ (sphericalScatteredWave3D k (fun _ ↦ c)) (r • e₀) := by
    rw [funext (sphericalScatteredWave3D_def k (fun _ ↦ c))]
    have hexp_d : DifferentiableAt ℝ
        (fun y : Vec3 ↦ c * Complex.exp (Complex.I * ((k * ‖y‖ : ℝ) : ℂ))) (r • e₀) :=
      ((((Complex.ofRealCLM.hasFDerivAt.comp (r • e₀)
        ((hasFDerivAt_norm_vec3 hx_ne).const_mul k)).const_mul Complex.I).cexp).const_mul
        c).differentiableAt
    have hnormC_d : DifferentiableAt ℝ (fun y : Vec3 ↦ (‖y‖ : ℂ)) (r • e₀) :=
      (Complex.ofRealCLM.hasFDerivAt.comp (r • e₀)
        (hasFDerivAt_norm_vec3 hx_ne)).differentiableAt
    have hinvC_d : DifferentiableAt ℝ (fun y : Vec3 ↦ ((‖y‖ : ℂ))⁻¹) (r • e₀) :=
      hnormC_d.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx_ne))
    exact (hexp_d.mul hinvC_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Pi.mul_apply]; rw [div_eq_mul_inv])
  intro heq
  rw [probCurrent_add hbar m hdiff₁ hdiff₂] at heq
  have heq' :
      interferenceCurrent hbar m (incidentPlaneWave3D k)
        (sphericalScatteredWave3D k (fun _ ↦ c)) (r • e₀) +
        probCurrent hbar m (sphericalScatteredWave3D k (fun _ ↦ c)) (r • e₀) =
      probCurrent hbar m (sphericalScatteredWave3D k (fun _ ↦ c)) (r • e₀) := by
    calc interferenceCurrent hbar m (incidentPlaneWave3D k)
            (sphericalScatteredWave3D k (fun _ ↦ c)) (r • e₀) +
          probCurrent hbar m (sphericalScatteredWave3D k (fun _ ↦ c)) (r • e₀)
        = (probCurrent hbar m (incidentPlaneWave3D k) (r • e₀) +
            probCurrent hbar m (sphericalScatteredWave3D k (fun _ ↦ c)) (r • e₀) +
            interferenceCurrent hbar m (incidentPlaneWave3D k)
              (sphericalScatteredWave3D k (fun _ ↦ c)) (r • e₀)) -
          probCurrent hbar m (incidentPlaneWave3D k) (r • e₀) := by abel
      _ = probCurrent hbar m (sphericalScatteredWave3D k (fun _ ↦ c)) (r • e₀) := heq
  have h2 := congr_arg (fun v : Vec3 ↦ v 2) heq'
  simp only [PiLp.add_apply, add_eq_right] at h2
  rw [hint_eq] at h2
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hhbar.ne' hk.ne') (mul_ne_zero hm.ne' hr.ne'))
    htrig_ne h2

/-- Phase argument $\Phi_\times(\gamma, \rho, \theta, \delta_0) =
\rho s(\theta) - 2\gamma \ln(\rho s(\theta)) + 2\delta_0$ governing interference oscillations
between the distorted incoming and scattered Coulomb waves. -/
noncomputable def interferencePhase (γ ρ θ δ₀ : ℝ) : ℝ :=
  ρ * angularVar θ - 2 * γ * Real.log (ρ * angularVar θ) + 2 * δ₀

lemma interferencePhase_def (γ ρ θ δ₀ : ℝ) :
    interferencePhase γ ρ θ δ₀ =
      ρ * angularVar θ - 2 * γ * Real.log (ρ * angularVar θ) + 2 * δ₀ := by rfl

/-- Local orthoradial oscillation wavelength
$\lambda_{\mathrm{osc}}(k, \gamma, \rho, \theta) =
\frac{2\pi}{k \sin\theta (1 - 2\gamma / (\rho s(\theta)))}$ of the interference current. -/
noncomputable def orthoradialWavelength (k γ ρ θ : ℝ) : ℝ :=
  2 * π / (k * Real.sin θ * (1 - 2 * γ / (ρ * angularVar θ)))

lemma orthoradialWavelength_def (k γ ρ θ : ℝ) :
    orthoradialWavelength k γ ρ θ =
      2 * π / (k * Real.sin θ * (1 - 2 * γ / (ρ * angularVar θ))) := by rfl

/-- Exact radial projection of the interference current between `distortedPlaneWave3D` and
`distortedScatteredWave3D` off the beam axis at polar angle $\theta \in (0, \pi)$, for any real
phase shift $\delta_0$ satisfying $e^{2i\delta_0} = \Gamma(1+i\gamma)/\Gamma(1-i\gamma)$. -/
theorem inner_interferenceCurrent_distorted_radialUnit (hbar m : ℝ) {k : ℝ} (hk : 0 < k) (γ : ℝ)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {x : Vec3} (hρ : cylindricalRadius x ≠ 0)
    (hx2 : x 2 = ‖x‖ * Real.cos θ) {δ₀ : ℝ}
    (hδ₀ : Complex.exp (2 * Complex.I * (δ₀ : ℂ)) = coulombPhaseFactor 0 γ) :
    inner ℝ (interferenceCurrent hbar m
        (distortedPlaneWave3D k γ) (distortedScatteredWave3D k γ) x) (radialUnit x) =
      -(hbar * γ / (m * ‖x‖)) * (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2 *
          Real.cos ((k * ‖x‖) * angularVar θ -
            2 * γ * Real.log ((k * ‖x‖) * angularVar θ) + 2 * δ₀) +
        (hbar * γ / (m * k * ‖x‖ ^ 2 * angularVar θ)) *
          Real.sin ((k * ‖x‖) * angularVar θ -
            2 * γ * Real.log ((k * ‖x‖) * angularVar θ) + 2 * δ₀) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_of_cylindricalRadius_ne_zero hρ
  have hx : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hzeta_pos : 0 < ‖x‖ - x 2 := norm_sub_z_pos_of_cylindricalRadius_ne_zero hρ
  have hφ₁ : HasFDerivAt (fun y : Vec3 ↦ k * y 2 + γ * Real.log (k * (‖y‖ - y 2)))
      (innerSL ℝ (k • unitZ + (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ))) x :=
    (((hasFDerivAt_z_coord x).const_mul k).add
      (hasFDerivAt_log_mul_norm_sub_z hk γ hρ)).congr_fderiv (by
        ext v; simp)
  have hΦ₂ : HasFDerivAt (fun y : Vec3 ↦ k * ‖y‖ - γ * Real.log (k * (‖y‖ - y 2)) + 2 * δ₀)
      (innerSL ℝ (k • radialUnit x - (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ))) x :=
    ((((hasFDerivAt_norm_vec3 hx).const_mul k).sub
      (hasFDerivAt_log_mul_norm_sub_z hk γ hρ)).add_const (2 * δ₀)).congr_fderiv (by
        ext v; simp)
  have hb : HasFDerivAt (fun y : Vec3 ↦ -(γ / (k * (‖y‖ - y 2))))
      (innerSL ℝ ((γ / (k * (‖x‖ - x 2) ^ 2)) • (radialUnit x - unitZ))) x :=
    ((hasFDerivAt_div_k_norm_sub_z (-γ) hk.ne' hρ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [neg_div])).congr_fderiv (by
        rw [neg_div, neg_neg])
  have ha : HasFDerivAt (fun _ : Vec3 ↦ (1 : ℝ)) (innerSL ℝ (0 : Vec3)) x := by
    simpa using hasFDerivAt_const (1 : ℝ) x
  have hψ₂_eq : distortedScatteredWave3D k γ = fun y : Vec3 ↦
      ((-(γ / (k * (‖y‖ - y 2))) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((k * ‖y‖ - γ * Real.log (k * (‖y‖ - y 2)) + 2 * δ₀ : ℝ) : ℂ)) := by
    ext y
    rw [distortedScatteredWave3D_def, ← hδ₀, mul_assoc (-(((γ / (k * (‖y‖ - y 2)) : ℝ) : ℂ))),
      ← Complex.exp_add, Complex.ofReal_neg]
    congr 2; push_cast; ring
  have hψ₁_eq : distortedPlaneWave3D k γ = fun y : Vec3 ↦
      ((1 : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((k * y 2 + γ * Real.log (k * (‖y‖ - y 2)) : ℝ) : ℂ)) :=
    funext fun y ↦ by rw [distortedPlaneWave3D_def]; simp
  rw [hψ₁_eq, hψ₂_eq, interferenceCurrent_real_cexp_mul_real_cexp hbar m ha hb hφ₁ hΦ₂]
  have hw_sum : (k • unitZ + (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ)) +
      (k • radialUnit x - (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ)) =
      k • (unitZ + radialUnit x) := by
    ext i; simp [smul_eq_mul]
  rw [hw_sum]
  have harg_eq : (k * ‖x‖ - γ * Real.log (k * (‖x‖ - x 2)) + 2 * δ₀) -
      (k * x 2 + γ * Real.log (k * (‖x‖ - x 2))) =
      (k * ‖x‖) * angularVar θ - 2 * γ * Real.log ((k * ‖x‖) * angularVar θ) + 2 * δ₀ := by
    have hu : k * (‖x‖ - x 2) = (k * ‖x‖) * angularVar θ := by
      rw [hx2, angularVar_def]; ring
    rw [hu, hx2, angularVar_def]; ring
  rw [harg_eq]
  simp only [one_mul, one_smul, smul_zero, sub_zero]
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_radialUnit hx, one_pow,
    radialUnit_def, real_inner_smul_right, inner_unitZ_left]
  have hsin_half : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1)
      (by linarith [hθ.2, Real.pi_pos])).ne'
  have h1_add_cos : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h; linarith
  have hs_pos : angularVar θ ≠ 0 := by
    rw [angularVar_eq_two_mul_sin_sq]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin_half)
  have hcot : (1 + Real.cos θ) / angularVar θ = (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2 := by
    rw [h1_add_cos, angularVar_eq_two_mul_sin_sq, div_pow]
    field_simp [hsin_half]
  set P := (k * ‖x‖) * angularVar θ - 2 * γ * Real.log ((k * ‖x‖) * angularVar θ) + 2 * δ₀
  have hzeta_θ : ‖x‖ - x 2 = ‖x‖ * angularVar θ := by rw [hx2, angularVar_def]; ring
  rw [hzeta_θ, hx2]
  have h1 : (hbar / m) * (-(γ / (k * (‖x‖ * angularVar θ))) * Real.cos P *
      (k * (‖x‖⁻¹ * (‖x‖ * Real.cos θ) + 1))) =
      -(hbar * γ / (m * ‖x‖)) * ((1 + Real.cos θ) / angularVar θ) * Real.cos P := by
    field_simp [hk.ne', hx_pos.ne', hs_pos]; ring
  have h2 : (hbar / m) * (Real.sin P * ((γ / (k * (‖x‖ * angularVar θ) ^ 2)) *
      (1 - ‖x‖⁻¹ * (‖x‖ * Real.cos θ)))) =
      (hbar * γ / (m * k * ‖x‖ ^ 2 * angularVar θ)) * Real.sin P := by
    have h1c : 1 - ‖x‖⁻¹ * (‖x‖ * Real.cos θ) = angularVar θ := by
      rw [angularVar_def]; field_simp [hx_pos.ne']
    rw [h1c]; field_simp [hk.ne', hx_pos.ne', hs_pos]
  rw [mul_add, h1, h2, hcot]

/-- Specialization of `inner_interferenceCurrent_distorted_radialUnit` to the canonical Coulomb
phase shift $\delta_0 = \arg\Gamma(1 + i\gamma)$ (`coulombPhaseShift 0 γ`). -/
theorem inner_interferenceCurrent_distorted_radialUnit_coulombPhaseShift (hbar m : ℝ) {k : ℝ}
    (hk : 0 < k) (γ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {x : Vec3} (hρ : cylindricalRadius x ≠ 0)
    (hx2 : x 2 = ‖x‖ * Real.cos θ) :
    inner ℝ (interferenceCurrent hbar m
        (distortedPlaneWave3D k γ) (distortedScatteredWave3D k γ) x) (radialUnit x) =
      -(hbar * γ / (m * ‖x‖)) * (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2 *
          Real.cos (interferencePhase γ (k * ‖x‖) θ (coulombPhaseShift 0 γ)) +
        (hbar * γ / (m * k * ‖x‖ ^ 2 * angularVar θ)) *
          Real.sin (interferencePhase γ (k * ‖x‖) θ (coulombPhaseShift 0 γ)) := by
  rw [interferencePhase_def]
  exact inner_interferenceCurrent_distorted_radialUnit hbar m hk γ hθ hρ hx2
    (exp_two_mul_I_coulombPhaseShift 0 γ)

/-- Along any unit ray $r\mathbf{u}$ ($\theta \in (0, \pi)$), the radial interference current
between `distortedPlaneWave3D` and `distortedScatteredWave3D` matches its leading
$-(\hbar\gamma / (m r))\cot^2(\theta/2)\cos(\rho s - 2\gamma\ln(\rho s) + 2\delta_0)$ oscillation
up to $\mathcal{O}(1 / r^2)$ as $r \to +\infty$. -/
theorem isBigO_inner_interferenceCurrent_distorted_ray_sub (hbar m : ℝ) {k : ℝ} (hk : 0 < k)
    (γ : ℝ) {u : Vec3} {θ : ℝ} (hu_norm : ‖u‖ = 1) (hu2 : u 2 = Real.cos θ) (hθ : θ ∈ Ioo 0 π)
    {δ₀ : ℝ} (hδ₀ : Complex.exp (2 * Complex.I * (δ₀ : ℂ)) = coulombPhaseFactor 0 γ) :
    (fun r : ℝ ↦
        inner ℝ (interferenceCurrent hbar m
            (distortedPlaneWave3D k γ) (distortedScatteredWave3D k γ) (r • u))
          (radialUnit (r • u)) -
        (-(hbar * γ / (m * r)) * (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2 *
          Real.cos (interferencePhase γ (k * r) θ δ₀)))
      =O[atTop] fun r : ℝ ↦ 1 / r ^ 2 := by
  have hu_ρ := cylindricalRadius_ne_zero_of_unit_cos hu_norm hu2 hθ
  rw [Asymptotics.isBigO_iff]
  refine ⟨|hbar * γ / (m * k * angularVar θ)|, ?_⟩
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
  have hru_norm : ‖r • u‖ = r := by rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr.le]
  have hru2 : (r • u) 2 = ‖r • u‖ * Real.cos θ := by
    rw [hru_norm, PiLp.smul_apply, smul_eq_mul, hu2]
  rw [inner_interferenceCurrent_distorted_radialUnit hbar m hk γ hθ
      (smul_cylindricalRadius_ne_zero hr hu_ρ) hru2 hδ₀,
    hru_norm, ← interferencePhase_def, add_sub_cancel_left, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / r ^ 2),
    show hbar * γ / (m * k * r ^ 2 * angularVar θ) * Real.sin (interferencePhase γ (k * r) θ δ₀) =
      (hbar * γ / (m * k * angularVar θ)) * Real.sin (interferencePhase γ (k * r) θ δ₀) *
        (1 / r ^ 2) by ring,
    abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / r ^ 2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (by positivity)

/-- Polar-angle derivative of `interferencePhase` whenever $\rho > 0$ and $\cos\theta \neq 1$:
$\partial_\theta \Phi_\times = \rho \sin\theta (1 - 2\gamma / (\rho s(\theta)))$. -/
theorem deriv_interferencePhase_theta (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) (δ₀ : ℝ) :
    deriv (fun θ' ↦ interferencePhase γ ρ θ' δ₀) θ =
      ρ * Real.sin θ * (1 - 2 * γ / (ρ * angularVar θ)) := by
  have hs_pos : 0 < angularVar θ := angularVar_pos_of_cos_ne_one hθ
  have hρs_ne : ρ * angularVar θ ≠ 0 := (mul_pos hρ hs_pos).ne'
  have hd_ang : HasDerivAt angularVar (Real.sin θ) θ := by
    rw [funext angularVar_def]
    exact ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).congr_deriv (by simp)
  have hd_mul : HasDerivAt (fun θ' ↦ ρ * angularVar θ') (ρ * Real.sin θ) θ :=
    hd_ang.const_mul ρ
  have hd_log : HasDerivAt (fun θ' ↦ Real.log (ρ * angularVar θ'))
      ((ρ * Real.sin θ) / (ρ * angularVar θ)) θ :=
    hd_mul.log hρs_ne
  have hd_phase : HasDerivAt (fun θ' ↦ interferencePhase γ ρ θ' δ₀)
      (ρ * Real.sin θ - 2 * γ * ((ρ * Real.sin θ) / (ρ * angularVar θ))) θ := by
    rw [funext fun θ' ↦ interferencePhase_def γ ρ θ' δ₀]
    exact ((hd_mul.sub (hd_log.const_mul (2 * γ))).add_const (2 * δ₀)).congr_deriv (by simp)
  rw [hd_phase.deriv]; ring

/-- Orthoradial arc-length wavenumber $(1 / r) \partial_\theta \Phi_\times(\gamma, k r, \theta,
\delta_0) = k \sin\theta (1 - 2\gamma / (k r s(\theta)))$ for $k r > 0$ and $\cos\theta \neq 1$. -/
theorem one_div_mul_deriv_interferencePhase_eq {k r : ℝ} (hkr : 0 < k * r) (γ : ℝ) {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) (δ₀ : ℝ) :
    (1 / r) * deriv (fun θ' ↦ interferencePhase γ (k * r) θ' δ₀) θ =
      k * Real.sin θ * (1 - 2 * γ / ((k * r) * angularVar θ)) := by
  have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hkr
  rw [deriv_interferencePhase_theta γ hkr hθ δ₀]
  field_simp [hr_ne]

/-- Exact relation $2\pi / ((1 / r) \partial_\theta \Phi_\times) =
\lambda_{\mathrm{osc}}(k, \gamma, k r, \theta)$ for $k r > 0$ and $\cos\theta \neq 1$. -/
theorem two_pi_div_orthoradial_deriv_interferencePhase {k r : ℝ} (hkr : 0 < k * r) (γ : ℝ)
    {θ : ℝ} (hθ : Real.cos θ ≠ 1) (δ₀ : ℝ) :
    2 * π / ((1 / r) * deriv (fun θ' ↦ interferencePhase γ (k * r) θ' δ₀) θ) =
      orthoradialWavelength k γ (k * r) θ := by
  rw [one_div_mul_deriv_interferencePhase_eq hkr γ hθ δ₀, orthoradialWavelength_def]

/-- In the asymptotic validity domain $2|\gamma| < \rho s(\theta)$ with $k > 0$ and
$\theta \in (0, \pi)$, the orthoradial oscillation wavelength satisfies
$\lambda_{\mathrm{osc}}(k, \gamma, \rho, \theta) > (2\pi / k) / (2\sin\theta)$. -/
theorem orthoradialWavelength_gt_div_two_sin_of_lt_rho_mul_angularVar {k : ℝ} (hk : 0 < k)
    (γ ρ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hdom : 2 * |γ| < ρ * angularVar θ) :
    (2 * π / k) / (2 * Real.sin θ) < orthoradialWavelength k γ ρ θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hu_pos : 0 < ρ * angularVar θ := lt_of_le_of_lt (by positivity) hdom
  have hfac_pos : 0 < 1 - 2 * γ / (ρ * angularVar θ) := by
    have hle : 2 * γ ≤ 2 * |γ| := by linarith [le_abs_self γ]
    have hdiv_lt : 2 * γ / (ρ * angularVar θ) < 1 := (div_lt_one hu_pos).mpr (hle.trans_lt hdom)
    linarith
  have hfac_lt : 1 - 2 * γ / (ρ * angularVar θ) < 2 := by
    have hle : -(2 * γ) ≤ 2 * |γ| := by linarith [neg_le_abs γ]
    have hdiv_lt : -(2 * γ) / (ρ * angularVar θ) < 1 :=
      (div_lt_one hu_pos).mpr (hle.trans_lt hdom)
    rw [neg_div] at hdiv_lt; linarith
  rw [orthoradialWavelength_def, div_div, show k * (2 * Real.sin θ) = k * Real.sin θ * 2 by ring]
  exact div_lt_div_of_pos_left (mul_pos zero_lt_two Real.pi_pos)
    (mul_pos (mul_pos hk hsin) hfac_pos)
    (mul_lt_mul_of_pos_left hfac_lt (mul_pos hk hsin))

/-- In the asymptotic validity domain $2|\gamma| < \rho s(\theta)$ at small angles satisfying
$\sin\theta \le 1 / 2$ ($\theta \in (0, \pi)$), the orthoradial oscillation wavelength strictly
exceeds the scattered wavelength $2\pi / k$. -/
theorem orthoradialWavelength_gt_two_pi_div_of_sin_le_half {k : ℝ} (hk : 0 < k) (γ ρ : ℝ)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hdom : 2 * |γ| < ρ * angularVar θ)
    (hsin_le : Real.sin θ ≤ 1 / 2) :
    2 * π / k < orthoradialWavelength k γ ρ θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h2sin : 2 * Real.sin θ ≤ 1 := by linarith
  have hge : 2 * π / k ≤ (2 * π / k) / (2 * Real.sin θ) :=
    le_div_self (by positivity) (by positivity) h2sin
  exact lt_of_le_of_lt hge (orthoradialWavelength_gt_div_two_sin_of_lt_rho_mul_angularVar
    hk γ ρ hθ hdom)

/-- Small-angle divergence $\lambda_{\mathrm{osc}}(k, \gamma, \rho(\theta), \theta) \to +\infty$
as $\theta \to 0^+$ along any radial profile $\rho(\theta)$ remaining inside the asymptotic
validity domain $2|\gamma| < \rho(\theta) s(\theta)$ (including constant $\rho$ when $\gamma = 0$).
-/
theorem tendsto_orthoradialWavelength_nhdsGT_zero_of_lt_rho_mul_angularVar {k : ℝ} (hk : 0 < k)
    (γ : ℝ) {ρ : ℝ → ℝ} (hdom : ∀ᶠ θ in 𝓝[>] 0, 2 * |γ| < ρ θ * angularVar θ) :
    Tendsto (fun θ : ℝ ↦ orthoradialWavelength k γ (ρ θ) θ) (𝓝[>] 0) atTop := by
  have hsin_gt : Tendsto (fun θ : ℝ ↦ 2 * Real.sin θ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun θ : ℝ ↦ 2 * Real.sin θ := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hlow : Tendsto (fun θ : ℝ ↦ (2 * π / k) * (2 * Real.sin θ)⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos (mul_pos zero_lt_two Real.pi_pos) hk)
      (tendsto_inv_nhdsGT_zero.comp hsin_gt)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlow
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos, hdom] with θ hθ hθ_dom
  change (2 * π / k) * (2 * Real.sin θ)⁻¹ ≤ orthoradialWavelength k γ (ρ θ) θ
  rw [← div_eq_mul_inv]
  exact (orthoradialWavelength_gt_div_two_sin_of_lt_rho_mul_angularVar hk γ (ρ θ) hθ hθ_dom).le

/-- Spatial detector-window averaging bound: the average of $\cos((2\pi / \lambda_{\mathrm{osc}}) s
+ \varphi_0)$ over an orthoradial aperture $[0, L]$ ($L > 0$, $\lambda_{\mathrm{osc}} > 0$) is at
most $\lambda_{\mathrm{osc}} / (\pi L)$. -/
theorem abs_average_cos_oscillation_le {lamOsc L : ℝ} (hlam : 0 < lamOsc) (hL : 0 < L)
    (φ₀ : ℝ) :
    |(1 / L) * ∫ s in (0 : ℝ)..L, Real.cos ((2 * π / lamOsc) * s + φ₀)| ≤ lamOsc / (π * L) := by
  let κ : ℝ := 2 * π / lamOsc
  have hκ : 0 < κ := div_pos (mul_pos zero_lt_two Real.pi_pos) hlam
  have hftc : (∫ s in (0 : ℝ)..L, Real.cos (κ * s + φ₀)) =
      (Real.sin (κ * L + φ₀) - Real.sin φ₀) / κ := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ ↦ Real.sin (κ * t + φ₀) / κ) (Real.cos (κ * s + φ₀)) s := by
      intro s _
      have hlin : HasDerivAt (fun t : ℝ ↦ κ * t + φ₀) κ s := by
        simpa using ((hasDerivAt_id s).const_mul κ).add_const φ₀
      exact (hlin.sin.div_const κ).congr_deriv (by field_simp [hκ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 L), mul_zero, zero_add,
      sub_div]
  change |(1 / L) * ∫ s in (0 : ℝ)..L, Real.cos (κ * s + φ₀)| ≤ _
  rw [hftc, abs_mul, abs_of_pos (one_div_pos.mpr hL), abs_div, abs_of_pos hκ]
  have hnum : |Real.sin (κ * L + φ₀) - Real.sin φ₀| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (κ * L + φ₀), Real.abs_sin_le_one φ₀])
  calc (1 / L) * (|Real.sin (κ * L + φ₀) - Real.sin φ₀| / κ)
      ≤ (1 / L) * (2 / κ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hκ.le) (by positivity)
    _ = lamOsc / (π * L) := by dsimp only [κ]; field_simp [hlam.ne', hL.ne', Real.pi_ne_zero]

/-- Vanishing of the detector-averaged oscillatory interference pattern as the detector size
$L \to +\infty$ for any positive oscillation wavelength $\lambda_{\mathrm{osc}} > 0$. -/
theorem tendsto_average_cos_oscillation_atTop {lamOsc : ℝ} (hlam : 0 < lamOsc) (φ₀ : ℝ) :
    Tendsto (fun L : ℝ ↦ (1 / L) * ∫ s in (0 : ℝ)..L, Real.cos ((2 * π / lamOsc) * s + φ₀))
      atTop (𝓝 0) := by
  have hbound_zero : Tendsto (fun L : ℝ ↦ lamOsc / (π * L)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ ↦ (lamOsc / π) * L⁻¹) atTop (𝓝 ((lamOsc / π) * 0)) :=
      tendsto_inv_atTop_zero.const_mul (lamOsc / π)
    simpa [div_eq_mul_inv, mul_comm π, mul_assoc] using h1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_zero)
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with L hL
  rw [Real.norm_eq_abs]
  exact abs_average_cos_oscillation_le hlam hL φ₀

/-! ### 4. Subtracted Outgoing Currents and Backreaction Interference Cancellation -/

/-- The incoming $\gamma^2$ backreaction correction wave in $\mathbb{R}^3$:
$\psi_{\mathrm{back}}(x) = -\frac{i\gamma^2}{k(\|x\| - x_3)} \psi_{\mathrm{in}}(x)$. -/
noncomputable def backreactionWave3D (k γ : ℝ) (x : Vec3) : ℂ :=
  -Complex.I * ((γ ^ 2 / (k * (‖x‖ - x 2)) : ℝ) : ℂ) * distortedPlaneWave3D k γ x

lemma backreactionWave3D_def (k γ : ℝ) (x : Vec3) :
    backreactionWave3D k γ x =
      -Complex.I * ((γ ^ 2 / (k * (‖x‖ - x 2)) : ℝ) : ℂ) * distortedPlaneWave3D k γ x := by rfl

/-- Decomposition $\psi_{\mathrm{in},\gamma^2}(x) = \psi_{\mathrm{in}}(x) + \psi_{\mathrm{back}}(x)$
of the distorted incoming wave with backreaction. -/
theorem distortedPlaneWaveBackreaction3D_eq_add (k γ : ℝ) (x : Vec3) :
    distortedPlaneWaveBackreaction3D k γ x =
      distortedPlaneWave3D k γ x + backreactionWave3D k γ x := by
  rw [distortedPlaneWaveBackreaction3D_def, backreactionWave3D_def]; ring

private lemma differentiableAt_distortedPlaneWave3D {k : ℝ} (hk : 0 < k) (γ : ℝ) {x : Vec3}
    (hρ : cylindricalRadius x ≠ 0) :
    DifferentiableAt ℝ (distortedPlaneWave3D k γ) x := by
  rw [funext (distortedPlaneWave3D_def k γ)]
  exact (((Complex.ofRealCLM.hasFDerivAt.comp x
    (((hasFDerivAt_z_coord x).const_mul k).add
      (hasFDerivAt_log_mul_norm_sub_z hk γ hρ))).const_mul Complex.I).cexp).differentiableAt

private lemma differentiableAt_backreactionWave3D {k : ℝ} (hk : 0 < k) (γ : ℝ) {x : Vec3}
    (hρ : cylindricalRadius x ≠ 0) :
    DifferentiableAt ℝ (backreactionWave3D k γ) x := by
  rw [funext (backreactionWave3D_def k γ)]
  have ha : DifferentiableAt ℝ (fun y : Vec3 ↦ ((γ ^ 2 / (k * (‖y‖ - y 2)) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      (hasFDerivAt_div_k_norm_sub_z (γ ^ 2) hk.ne' hρ).differentiableAt
  exact ((differentiableAt_const (-Complex.I)).mul ha).mul
    (differentiableAt_distortedPlaneWave3D hk γ hρ)

private lemma differentiableAt_exactWavefunction {k : ℝ} (γ : ℝ) {x : Vec3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (exactWavefunction (k • unitZ) γ) x := by
  have hb : ∀ n : ℕ, (1 : ℂ) + (n : ℂ) ≠ 0 := fun n h ↦ by
    have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk_diff : Differentiable ℝ (Complex.kummerM (-Complex.I * (γ : ℂ)) 1) :=
    (((Complex.analyticOnNhd_kummerM (-Complex.I * (γ : ℂ)) hb).contDiff
      (n := (1 : ℕ))).restrict_scalars ℝ).differentiable one_ne_zero
  rw [funext (exactWavefunction_def (k • unitZ) γ)]
  have hnorm := hasFDerivAt_norm_vec3 hx
  have hinner : HasFDerivAt (fun y : Vec3 ↦ inner ℝ (k • unitZ) y)
      (innerSL ℝ (k • unitZ)) x :=
    (innerSL ℝ (k • unitZ)).hasFDerivAt
  have h1 : DifferentiableAt ℝ
      (fun y : Vec3 ↦ Complex.exp (Complex.I * (inner ℝ (k • unitZ) y : ℂ))) x :=
    (((Complex.ofRealCLM.hasFDerivAt.comp x hinner).const_mul Complex.I).cexp).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Vec3 ↦
      Complex.kummerM (-Complex.I * (γ : ℂ)) 1
        (Complex.I * ((‖k • unitZ‖ * ‖y‖ - inner ℝ (k • unitZ) y : ℝ) : ℂ))) x :=
    (hk_diff _).comp x
      ((Complex.ofRealCLM.hasFDerivAt.comp x
        ((hnorm.const_mul ‖k • unitZ‖).sub hinner)).const_mul Complex.I).differentiableAt
  exact (h1.mul_const (exactNormConst γ)).mul h2

/-- Exact probability current of `backreactionWave3D` off the beam axis:
$\mathbf{J}[\psi_{\mathrm{back}}](x) = (\gamma^2 / (k(\|x\| - x_3)))^2
\mathbf{J}[\psi_{\mathrm{in}}](x)$. -/
theorem probCurrent_backreactionWave3D (hbar m : ℝ) {k : ℝ} (hk : 0 < k) (γ : ℝ) {x : Vec3}
    (hρ : cylindricalRadius x ≠ 0) :
    probCurrent hbar m (backreactionWave3D k γ) x =
      (γ ^ 2 / (k * (‖x‖ - x 2))) ^ 2 • probCurrent hbar m (distortedPlaneWave3D k γ) x := by
  let w : Vec3 := k • unitZ + (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ)
  have hφ : HasFDerivAt (fun y : Vec3 ↦ k * y 2 + γ * Real.log (k * (‖y‖ - y 2)))
      (innerSL ℝ w) x :=
    (((hasFDerivAt_z_coord x).const_mul k).add
      (hasFDerivAt_log_mul_norm_sub_z hk γ hρ)).congr_fderiv (by
        ext v; simp [w])
  have ha : DifferentiableAt ℝ (fun y : Vec3 ↦ γ ^ 2 / (k * (‖y‖ - y 2))) x :=
    (hasFDerivAt_div_k_norm_sub_z (γ ^ 2) hk.ne' hρ).differentiableAt
  have hfun₁ : backreactionWave3D k γ = fun y : Vec3 ↦
      ((γ ^ 2 / (k * (‖y‖ - y 2)) : ℝ) : ℂ) * (-Complex.I) *
        Complex.exp (Complex.I * ((k * y 2 + γ * Real.log (k * (‖y‖ - y 2)) : ℝ) : ℂ)) :=
    funext fun y ↦ by rw [backreactionWave3D_def, distortedPlaneWave3D_def]; ring
  have hfun₂ : distortedPlaneWave3D k γ = fun y : Vec3 ↦
      ((1 : ℝ) : ℂ) * (1 : ℂ) *
        Complex.exp (Complex.I * ((k * y 2 + γ * Real.log (k * (‖y‖ - y 2)) : ℝ) : ℂ)) :=
    funext fun y ↦ by rw [distortedPlaneWave3D_def]; simp
  have hnorm_negI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
  rw [hfun₁, probCurrent_real_mul_const_cexp hbar m hnorm_negI ha hφ,
    hfun₂, probCurrent_real_mul_const_cexp hbar m norm_one (differentiableAt_const 1) hφ,
    one_pow, mul_one, smul_smul, mul_comm ((γ ^ 2 / (k * (‖x‖ - x 2))) ^ 2)]

/-- Along any non-forward unit ray ($\mathbf{u} \neq \mathbf{e}_z$, $k > 0$), subtracting the
uncorrected distorted incoming wave $\psi_{\mathrm{in}}$ from the exact Coulomb wavefunction leaves
the distorted outgoing scattered wave plus the $\mathcal{O}(1 / r)$ backreaction wave
$\psi_{\mathrm{back}}$ (with $\mathcal{O}(1 / r^2)$ remainder). -/
theorem exactWavefunction_sub_distortedPlaneWave3D_ray {k : ℝ} (hk : 0 < k) (γ : ℝ) {u : Vec3}
    (hu_norm : ‖u‖ = 1) (hu_ne : u ≠ unitZ) :
    (fun r : ℝ ↦
        (exactWavefunction (k • unitZ) γ (r • u) - distortedPlaneWave3D k γ (r • u)) -
          (distortedScatteredWave3D k γ (r • u) + backreactionWave3D k γ (r • u)))
      =O[atTop] fun r : ℝ ↦ r ^ (-2 : ℤ) := by
  refine (isBigO_exactWavefunction_sub_distorted_ray hk γ hu_norm hu_ne).congr' ?_
    EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun r ↦ by
    dsimp only; rw [distortedPlaneWaveBackreaction3D_eq_add]; ring

/-- Along any non-forward unit ray ($\mathbf{u} \neq \mathbf{e}_z$, $k > 0$), subtracting the
backreaction-corrected incoming wave $\psi_{\mathrm{in},\gamma^2}$ from the exact Coulomb
wavefunction leaves purely `distortedScatteredWave3D` up to $\mathcal{O}(1 / r^2)$. -/
theorem exactWavefunction_sub_distortedPlaneWaveBackreaction3D_ray {k : ℝ} (hk : 0 < k) (γ : ℝ)
    {u : Vec3} (hu_norm : ‖u‖ = 1) (hu_ne : u ≠ unitZ) :
    (fun r : ℝ ↦
        (exactWavefunction (k • unitZ) γ (r • u) -
            distortedPlaneWaveBackreaction3D k γ (r • u)) -
          distortedScatteredWave3D k γ (r • u))
      =O[atTop] fun r : ℝ ↦ r ^ (-2 : ℤ) := by
  refine (isBigO_exactWavefunction_sub_distorted_ray hk γ hu_norm hu_ne).congr' ?_
    EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun r ↦ by dsimp only; ring

/-- Exact identity relating `exactOutgoingCurrent` ($\mathbf{J}[\psi - \psi_{\mathrm{in}}]$) and
`exactOutgoingCurrentBackreaction` ($\mathbf{J}[\psi - \psi_{\mathrm{in},\gamma^2}]$) off the beam
axis via the current of `backreactionWave3D` and its interference with
$\psi - \psi_{\mathrm{in},\gamma^2}$. -/
theorem exactOutgoingCurrent_sub_exactOutgoingCurrentBackreaction (hbar m : ℝ) {k : ℝ}
    (hk : 0 < k) (γ : ℝ) {x : Vec3} (hρ : cylindricalRadius x ≠ 0) :
    exactOutgoingCurrent hbar m k γ x - exactOutgoingCurrentBackreaction hbar m k γ x =
      probCurrent hbar m (backreactionWave3D k γ) x +
        interferenceCurrent hbar m
          (fun y ↦ exactWavefunction (k • unitZ) γ y - distortedPlaneWaveBackreaction3D k γ y)
          (backreactionWave3D k γ) x := by
  have hx : x ≠ 0 := norm_pos_iff.mp (norm_pos_of_cylindricalRadius_ne_zero hρ)
  have hexact_diff := differentiableAt_exactWavefunction (k := k) γ hx
  have hback_diff : DifferentiableAt ℝ (backreactionWave3D k γ) x :=
    differentiableAt_backreactionWave3D hk γ hρ
  have hin_γ2_diff : DifferentiableAt ℝ (distortedPlaneWaveBackreaction3D k γ) x := by
    rw [funext (distortedPlaneWaveBackreaction3D_eq_add k γ)]
    exact (differentiableAt_distortedPlaneWave3D hk γ hρ).add hback_diff
  have hdiff_sub : DifferentiableAt ℝ
      (fun y : Vec3 ↦ exactWavefunction (k • unitZ) γ y - distortedPlaneWaveBackreaction3D k γ y)
      x :=
    hexact_diff.sub hin_γ2_diff
  have hsum_fn : (fun y : Vec3 ↦ exactWavefunction (k • unitZ) γ y - distortedPlaneWave3D k γ y) =
      fun y ↦ (exactWavefunction (k • unitZ) γ y - distortedPlaneWaveBackreaction3D k γ y) +
        backreactionWave3D k γ y :=
    funext fun y ↦ by rw [distortedPlaneWaveBackreaction3D_eq_add]; ring
  rw [exactOutgoingCurrent_def, exactOutgoingCurrentBackreaction_def, hsum_fn,
    probCurrent_add hbar m hdiff_sub hback_diff]
  abel

/-- Exact radial interference current between the distorted outgoing scattered wave
`distortedScatteredWave3D` and the incoming $\gamma^2$ backreaction wave `backreactionWave3D`,
exhibiting the oscillatory $\mathcal{O}(1 / \|x\|^2)$ pattern present in `exactOutgoingCurrent` and
eliminated by `exactOutgoingCurrentBackreaction`. -/
theorem inner_interferenceCurrent_distortedScattered_backreaction_radialUnit (hbar m : ℝ)
    {k : ℝ} (hk : 0 < k) (γ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {x : Vec3}
    (hρ : cylindricalRadius x ≠ 0) (hx2 : x 2 = ‖x‖ * Real.cos θ) {δ₀ : ℝ}
    (hδ₀ : Complex.exp (2 * Complex.I * (δ₀ : ℂ)) = coulombPhaseFactor 0 γ) :
    inner ℝ (interferenceCurrent hbar m
        (distortedScatteredWave3D k γ) (backreactionWave3D k γ) x) (radialUnit x) =
      (hbar * γ ^ 3 / (m * k * ‖x‖ ^ 2)) *
          ((1 + Real.cos θ) / angularVar θ ^ 2) *
          Real.sin (interferencePhase γ (k * ‖x‖) θ δ₀) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_of_cylindricalRadius_ne_zero hρ
  have hx : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hzeta_pos : 0 < ‖x‖ - x 2 := norm_sub_z_pos_of_cylindricalRadius_ne_zero hρ
  have hφ₁ : HasFDerivAt
      (fun y : Vec3 ↦ k * y 2 + γ * Real.log (k * (‖y‖ - y 2)) - π / 2)
      (innerSL ℝ (k • unitZ + (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ))) x :=
    ((((hasFDerivAt_z_coord x).const_mul k).add
      (hasFDerivAt_log_mul_norm_sub_z hk γ hρ)).sub_const (π / 2)).congr_fderiv (by
        ext v; simp)
  have hΦ₂ : HasFDerivAt (fun y : Vec3 ↦ k * ‖y‖ - γ * Real.log (k * (‖y‖ - y 2)) + 2 * δ₀)
      (innerSL ℝ (k • radialUnit x - (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ))) x :=
    ((((hasFDerivAt_norm_vec3 hx).const_mul k).sub
      (hasFDerivAt_log_mul_norm_sub_z hk γ hρ)).add_const (2 * δ₀)).congr_fderiv (by
        ext v; simp)
  have ha := hasFDerivAt_div_k_norm_sub_z (γ ^ 2) hk.ne' hρ
  have hb : HasFDerivAt (fun y : Vec3 ↦ -(γ / (k * (‖y‖ - y 2))))
      (innerSL ℝ ((γ / (k * (‖x‖ - x 2) ^ 2)) • (radialUnit x - unitZ))) x :=
    ((hasFDerivAt_div_k_norm_sub_z (-γ) hk.ne' hρ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [neg_div])).congr_fderiv (by
        rw [neg_div, neg_neg])
  have hback_exp : backreactionWave3D k γ = fun y : Vec3 ↦
      ((γ ^ 2 / (k * (‖y‖ - y 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((k * y 2 + γ * Real.log (k * (‖y‖ - y 2)) - π / 2 : ℝ) : ℂ)) := by
    ext y
    rw [backreactionWave3D_def, distortedPlaneWave3D_def]
    have hexp : Complex.exp (Complex.I *
          ((k * y 2 + γ * Real.log (k * (‖y‖ - y 2)) - π / 2 : ℝ) : ℂ)) =
        -Complex.I * Complex.exp (Complex.I *
          ((k * y 2 + γ * Real.log (k * (‖y‖ - y 2)) : ℝ) : ℂ)) := by
      rw [show Complex.I * ((k * y 2 + γ * Real.log (k * (‖y‖ - y 2)) - π / 2 : ℝ) : ℂ) =
        -(π / 2 * Complex.I) +
          Complex.I * ((k * y 2 + γ * Real.log (k * (‖y‖ - y 2)) : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [hexp]; ring
  have hscat_exp : distortedScatteredWave3D k γ = fun y : Vec3 ↦
      ((-(γ / (k * (‖y‖ - y 2))) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((k * ‖y‖ - γ * Real.log (k * (‖y‖ - y 2)) + 2 * δ₀ : ℝ) : ℂ)) := by
    ext y
    rw [distortedScatteredWave3D_def, ← hδ₀, mul_assoc (-(((γ / (k * (‖y‖ - y 2)) : ℝ) : ℂ))),
      ← Complex.exp_add, Complex.ofReal_neg]
    congr 2; push_cast; ring
  rw [interferenceCurrent_comm, hback_exp, hscat_exp,
    interferenceCurrent_real_cexp_mul_real_cexp hbar m ha hb hφ₁ hΦ₂]
  have hw_sum : (k • unitZ + (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ)) +
      (k • radialUnit x - (γ / (‖x‖ - x 2)) • (radialUnit x - unitZ)) =
      k • (unitZ + radialUnit x) := by
    ext i; simp [smul_eq_mul]
  have hamp_diff : (γ ^ 2 / (k * (‖x‖ - x 2))) •
        ((γ / (k * (‖x‖ - x 2) ^ 2)) • (radialUnit x - unitZ)) -
      (-(γ / (k * (‖x‖ - x 2)))) •
        ((-(γ ^ 2 / (k * (‖x‖ - x 2) ^ 2))) • (radialUnit x - unitZ)) = 0 := by
    ext i; simp [smul_eq_mul]; ring
  have hΔ : (k * ‖x‖ - γ * Real.log (k * (‖x‖ - x 2)) + 2 * δ₀) -
      (k * x 2 + γ * Real.log (k * (‖x‖ - x 2)) - π / 2) =
      interferencePhase γ (k * ‖x‖) θ δ₀ + π / 2 := by
    have hu : k * (‖x‖ - x 2) = (k * ‖x‖) * angularVar θ := by rw [hx2, angularVar_def]; ring
    rw [interferencePhase_def, hu, hx2, angularVar_def]; ring
  have hsin_half : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1)
      (by linarith [hθ.2, Real.pi_pos])).ne'
  have hs_ne : angularVar θ ≠ 0 := by
    rw [angularVar_eq_two_mul_sin_sq]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin_half)
  have hzeta_θ : ‖x‖ - x 2 = ‖x‖ * angularVar θ := by rw [hx2, angularVar_def]; ring
  rw [hw_sum, hamp_diff, smul_zero, add_zero, hΔ, Real.cos_add_pi_div_two,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq, norm_radialUnit hx, one_pow,
    radialUnit_def, real_inner_smul_right, inner_unitZ_left, hzeta_θ, hx2]
  field_simp [hk.ne', hx_pos.ne', hs_ne]
  ring

end Papers.arxiv_2211_14113

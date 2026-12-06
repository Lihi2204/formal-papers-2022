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
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2211_14113.Defs

import PaperLib.Analysis.Fourier.RadialBessel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Section 2: Schrödinger Equation, Probability Currents, and Born Cross-Section

Formalization of Sections 1 and 2 of Pijnenburg, Cusin, Pitrou,
and Uzan, *Rutherford scattering of quantum and classical fields* (`arXiv:2211.14113v1`), under
standard Lean axioms: Coulomb Schrödinger rescaling, plane-wave and spherical scattered-wave
currents and cross-section, momentum transfer, radial Born Fourier reduction, power-law and
Yukawa integrals with the $\mu \to 0^+$ limit, and the $\theta \to 0$ forward divergence.
-/

public section

namespace Papers.arxiv_2211_14113

open Asymptotics Bornology Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped Laplacian Real Topology

/-! ### 1. Coulomb Schrödinger Equation and Dimensionless Radial Rescaling -/

/-- Equivalence between $-(\hbar^2 / (2m))\Delta\psi + V(\|x\|)\psi = E\psi$ with $V(r) = A / r$
and $\Delta\psi + (k^2 - 2\gamma k / \|x\|)\psi = 0$ when $\hbar^2 k^2 = 2 m E$. -/
theorem schrodingerEq_coulomb_iff {hbar m A E k : ℝ} (hhbar : hbar ≠ 0) (hm : m ≠ 0)
    (hk : k ≠ 0) (hE : hbar ^ 2 * k ^ 2 = 2 * m * E) {ψ : Vec3 → ℂ} {x : Vec3} (hx : x ≠ 0) :
    -(hbar ^ 2 / (2 * m)) • Δ ψ x + coulombPotential A ‖x‖ • ψ x = E • ψ x ↔
      Δ ψ x + ((k ^ 2 - 2 * sommerfeldParam m A hbar k * k / ‖x‖ : ℝ) : ℂ) * ψ x = 0 := by
  rw [coulombPotential_def, sommerfeldParam_def]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hfac : (-((hbar ^ 2 / (2 * m) : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr
      (div_ne_zero (pow_ne_zero 2 hhbar) (mul_ne_zero two_ne_zero hm))
  have hcoeffC : (-((hbar ^ 2 / (2 * m) : ℝ)) : ℂ) *
      ((k ^ 2 - 2 * (m * A / (hbar ^ 2 * k)) * k / ‖x‖ : ℝ) : ℂ) =
      ((A / ‖x‖ : ℝ) : ℂ) - (E : ℂ) := by
    exact_mod_cast (by field_simp [hhbar, hm, hk, hnorm]; linear_combination -‖x‖ * hE :
      -(hbar ^ 2 / (2 * m)) * (k ^ 2 - 2 * (m * A / (hbar ^ 2 * k)) * k / ‖x‖) = A / ‖x‖ - E)
  conv_rhs => rw [← mul_right_inj' hfac, mul_zero, mul_add, ← mul_assoc, hcoeffC]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private lemma hasFDerivAt_norm_vec3 {x : Vec3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Vec3 ↦ ‖y‖) (innerSL ℝ (radialUnit x)) x := by
  have hcomp : HasFDerivAt (fun y : Vec3 ↦ √(‖y‖ ^ 2))
      ((1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show (fun y : Vec3 ↦ √(‖y‖ ^ 2)) = fun y ↦ ‖y‖ from funext fun y ↦
    Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x)] at hcomp
  refine hcomp.congr_fderiv (by ext v; simp only [smul_apply, innerSL_apply_apply, radialUnit_def,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp)

private lemma gradient_norm_vec3 {x : Vec3} (hx : x ≠ 0) :
    gradient (fun y : Vec3 ↦ ‖y‖) x = radialUnit x :=
  HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
    ((hasFDerivAt_norm_vec3 hx).congr_fderiv
      (by ext v; simp [InnerProductSpace.toDual_apply_apply])))

private lemma laplacian_norm_vec3 {x : Vec3} (hx : x ≠ 0) :
    Δ (fun y : Vec3 ↦ ‖y‖) x = 2 / ‖x‖ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxpos
  let q : Vec3 → ℝ := fun y ↦ ‖y‖ ^ 2
  have hF : ContDiffAt ℝ 2 Real.sqrt (q x) := (ContDiffAt.rpow_const_of_ne (p := (1 / 2 : ℝ))
    contDiffAt_id hsq_pos.ne').congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hsq_pos] with t _ using Real.sqrt_eq_rpow t)
  have hΔ := ContDiffAt.laplacian_comp hF (contDiff_norm_sq ℝ).contDiffAt
  rw [show Real.sqrt ∘ q = fun y : Vec3 ↦ ‖y‖ from funext fun y ↦
    Real.sqrt_sq (norm_nonneg y)] at hΔ
  have hgrad_q : gradient q x = (2 : ℝ) • x := HasGradientAt.gradient
    (hasGradientAt_iff_hasFDerivAt.mpr ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv
      (by ext v; simp [InnerProductSpace.toDual_apply_apply])))
  have hd1_ev : deriv Real.sqrt =ᶠ[𝓝 (q x)] fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hsq_pos] with t (ht : 0 < t)
    rw [(Real.hasDerivAt_sqrt ht.ne').deriv, Real.sqrt_eq_rpow, Real.rpow_neg ht.le]; ring
  have hd2 : deriv (deriv Real.sqrt) (q x) = -(1 / (4 * ‖x‖ ^ 3)) := by
    rw [Filter.EventuallyEq.deriv_eq hd1_ev, ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl hsq_pos.ne')).const_mul (1 / 2 : ℝ)).deriv, ← Real.rpow_natCast ‖x‖ 2,
      ← Real.rpow_mul hxpos.le, show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ) - 1) = -((3 : ℕ) : ℝ) by
        norm_num, Real.rpow_neg hxpos.le, Real.rpow_natCast]; ring
  have hΔq : Δ q x = 6 := by
    dsimp only [q]; rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]; norm_num
  rw [hΔ, (Real.hasDerivAt_sqrt hsq_pos.ne').deriv, Real.sqrt_sq hxpos.le, hd2, hgrad_q, hΔq,
    norm_smul, Real.norm_of_nonneg zero_le_two]; field_simp [hxpos.ne']; ring

private lemma gradient_radial_real {g : ℝ → ℝ} {k : ℝ} {x : Vec3}
    (hx : x ≠ 0) (hg : DifferentiableAt ℝ g (k * ‖x‖)) :
    gradient (fun y : Vec3 ↦ g (k * ‖y‖)) x = (k * deriv g (k * ‖x‖)) • radialUnit x :=
  HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
    ((hg.hasDerivAt.comp_hasFDerivAt x ((hasFDerivAt_norm_vec3 hx).const_mul k)).congr_fderiv
      (by ext v; simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
        inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; ring)))

private lemma laplacian_radial_real {g : ℝ → ℝ} {k : ℝ} {x : Vec3}
    (hx : x ≠ 0) (hg : ContDiffAt ℝ 2 g (k * ‖x‖)) :
    Δ (fun y : Vec3 ↦ g (k * ‖y‖)) x =
      k ^ 2 * deriv (deriv g) (k * ‖x‖) + (2 * k / ‖x‖) * deriv g (k * ‖x‖) := by
  let F : ℝ → ℝ := fun r ↦ g (k * r)
  have hF : ContDiffAt ℝ 2 F ‖x‖ := hg.comp ‖x‖ (contDiffAt_const.mul contDiffAt_id)
  have hΔ := ContDiffAt.laplacian_comp hF (ContDiffAt.norm ℝ contDiffAt_id hx)
  have hd1_fun : deriv F = fun r ↦ k * deriv g (k * r) := funext (deriv_comp_mul_left k g)
  have hd2 : deriv (deriv F) ‖x‖ = k ^ 2 * deriv (deriv g) (k * ‖x‖) := by
    rw [hd1_fun, deriv_const_mul_field, deriv_comp_mul_left]; ring
  change Δ (F ∘ fun y : Vec3 ↦ ‖y‖) x = _
  rw [hΔ, congr_fun hd1_fun ‖x‖, hd2, gradient_norm_vec3 hx, norm_radialUnit hx,
    laplacian_norm_vec3 hx]; ring

private lemma clm_deriv_two {l : ℂ →L[ℝ] ℝ} {v : ℝ → ℂ} {ρ : ℝ} (hv : ContDiffAt ℝ 2 v ρ) :
    deriv (l ∘ v) ρ = l (deriv v ρ) ∧ deriv (deriv (l ∘ v)) ρ = l (deriv (deriv v) ρ) := by
  have hdv : DifferentiableAt ℝ (deriv v) ρ := ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff
    |>.contDiffAt.comp ρ (hv.fderiv_right (by norm_num))).differentiableAt one_ne_zero
  have hev : ∀ᶠ t in 𝓝 ρ, deriv (l ∘ v) t = l (deriv v t) := by
    filter_upwards [hv.eventually (by simp)] with t ht
    exact (l.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
  exact ⟨hev.self_of_nhds, (Filter.EventuallyEq.deriv_eq hev).trans
    (l.hasFDerivAt.comp_hasDerivAt ρ hdv.hasDerivAt).deriv⟩

private lemma fderiv_self_zero_of_radially_homogeneous {Y : Vec3 → ℂ} {x : Vec3}
    (hY_diff : DifferentiableAt ℝ Y x) (hY_hom : ∀ t : ℝ, 0 < t → Y (t • x) = Y x) :
    fderiv ℝ Y x x = 0 := by
  have hY1 : HasFDerivAt Y (fderiv ℝ Y x) ((1 : ℝ) • x) := by simpa using hY_diff.hasFDerivAt
  have hconst : (fun t : ℝ ↦ Y (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ Y x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using hY_hom t ht
  exact (hY1.comp_hasDerivAt (1 : ℝ) (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x)).unique
    ((hasDerivAt_const (1 : ℝ) (Y x)).congr_of_eventuallyEq hconst)

private lemma laplacian_radially_homogeneous {Y : Vec3 → ℂ} {x : Vec3}
    (hx : x ≠ 0) (hY_hom : ∀ (t : ℝ), 0 < t → ∀ y : Vec3, Y (t • y) = Y y) :
    Δ Y x = ((1 / ‖x‖ ^ 2 : ℝ) : ℂ) * Δ Y (radialUnit x) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hscale := congr_fun (TauCeti.laplacian_comp_smul_right ‖x‖ Y) (radialUnit x)
  rw [funext (hY_hom ‖x‖ hxpos), radialUnit_def, smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul,
    Complex.real_smul, ← radialUnit_def] at hscale
  rw [hscale, ← mul_assoc, show ((1 / ‖x‖ ^ 2 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) = 1 by
    push_cast; field_simp [hxpos.ne'], one_mul]

private lemma laplacian_real_radial_smul_angular {g : ℝ → ℝ} {Z : Vec3 → ℂ} {k : ℝ} {x : Vec3}
    (hx : x ≠ 0) (hg : ContDiffAt ℝ 2 g (k * ‖x‖)) (hZ : ContDiffAt ℝ 2 Z x)
    (hZ_hom : ∀ t : ℝ, 0 < t → Z (t • x) = Z x) :
    Δ (fun y : Vec3 ↦ g (k * ‖y‖) • Z y) x = g (k * ‖x‖) • Δ Z x +
      (k ^ 2 * deriv (deriv g) (k * ‖x‖) + (2 * k / ‖x‖) * deriv g (k * ‖x‖)) • Z x := by
  have hu : ContDiffAt ℝ 2 (fun y : Vec3 ↦ g (k * ‖y‖)) x :=
    hg.comp (g := g) x ((contDiffAt_const (c := k)).mul (ContDiffAt.norm ℝ contDiffAt_id hx))
  rw [ContDiffAt.laplacian_fun_smul hu hZ, gradient_radial_real hx
    (hg.differentiableAt (by norm_num)), map_smul, radialUnit_def, map_smul,
    fderiv_self_zero_of_radially_homogeneous (hZ.differentiableAt (by norm_num)) hZ_hom,
    smul_zero, smul_zero, smul_zero, add_zero, laplacian_radial_real hx hg]

/-- Dimensionless radial rescaling of the 3D Laplacian for $\psi(y) = v(k\|y\|) Y(y)$ with
$0$-homogeneous $Y$. -/
theorem laplacian_radial_mul_angular_rescaled {v : ℝ → ℂ} {Y : Vec3 → ℂ} {k : ℝ} {x : Vec3}
    (hk : k ≠ 0) (hx : x ≠ 0) (hv : ContDiffAt ℝ 2 v (k * ‖x‖))
    (hY : ContDiffAt ℝ 2 Y x) (hY_hom : ∀ (t : ℝ), 0 < t → ∀ y : Vec3, Y (t • y) = Y y) :
    Δ (fun y : Vec3 ↦ v (k * ‖y‖) * Y y) x = ((k ^ 2 : ℝ) : ℂ) *
      ((deriv (deriv v) (k * ‖x‖) + ((2 / (k * ‖x‖) : ℝ) : ℂ) * deriv v (k * ‖x‖)) * Y x +
        ((1 / (k * ‖x‖) ^ 2 : ℝ) : ℂ) * v (k * ‖x‖) * Δ Y (radialUnit x)) := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hrv : ContDiffAt ℝ 2 (Complex.reCLM ∘ v) (k * ‖x‖) :=
    Complex.reCLM.contDiff.contDiffAt.comp (k * ‖x‖) hv
  have hiv : ContDiffAt ℝ 2 (Complex.imCLM ∘ v) (k * ‖x‖) :=
    Complex.imCLM.contDiff.contDiffAt.comp (k * ‖x‖) hv
  have hk_cd : ContDiffAt ℝ 2 (fun y : Vec3 ↦ k * ‖y‖) x :=
    (contDiffAt_const (c := k)).mul (ContDiffAt.norm ℝ contDiffAt_id hx)
  let iY : Vec3 → ℂ := fun y ↦ Complex.I * Y y
  have hiY_cd : ContDiffAt ℝ 2 iY x := contDiffAt_const.mul hY
  have hs1 : ContDiffAt ℝ 2 (fun y ↦ (Complex.reCLM ∘ v) (k * ‖y‖) • Y y) x :=
    (hrv.comp (g := Complex.reCLM ∘ v) x hk_cd).smul hY
  have hs2 : ContDiffAt ℝ 2 (fun y ↦ (Complex.imCLM ∘ v) (k * ‖y‖) • iY y) x :=
    (hiv.comp (g := Complex.imCLM ∘ v) x hk_cd).smul hiY_cd
  have hsplit : (fun y : Vec3 ↦ v (k * ‖y‖) * Y y) =
      (fun y : Vec3 ↦ (Complex.reCLM ∘ v) (k * ‖y‖) • Y y) +
        (fun y : Vec3 ↦ (Complex.imCLM ∘ v) (k * ‖y‖) • iY y) := by
    ext y; simp only [Pi.add_apply, iY, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.real_smul]
    linear_combination -Y y * Complex.re_add_im (v (k * ‖y‖))
  obtain ⟨hdRe1, hdRe2⟩ := clm_deriv_two (l := Complex.reCLM) hv
  obtain ⟨hdIm1, hdIm2⟩ := clm_deriv_two (l := Complex.imCLM) hv
  have hΔiY : Δ iY x = Complex.I * Δ Y x :=
    ContDiffAt.laplacian_CLM_comp_left (l := ContinuousLinearMap.mul ℝ ℂ Complex.I) hY
  rw [hsplit, ContDiffAt.laplacian_add hs1 hs2,
    laplacian_real_radial_smul_angular hx hrv hY (fun t ht ↦ hY_hom t ht x),
    laplacian_real_radial_smul_angular hx hiv hiY_cd (fun t ht ↦ by simp [iY, hY_hom t ht x]),
    hdRe1, hdRe2, hdIm1, hdIm2, hΔiY, laplacian_radially_homogeneous hx hY_hom]
  simp only [iY, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul]
  have h2rho : ((2 * k / ‖x‖ : ℝ) : ℂ) = ((k ^ 2 : ℝ) : ℂ) * ((2 / (k * ‖x‖) : ℝ) : ℂ) := by
    push_cast; field_simp [hk, hxn]
  have hinv_sq : ((1 / ‖x‖ ^ 2 : ℝ) : ℂ) =
      ((k ^ 2 : ℝ) : ℂ) * ((1 / (k * ‖x‖) ^ 2 : ℝ) : ℂ) := by push_cast; field_simp [hk, hxn]
  rw [h2rho, hinv_sq]
  linear_combination
    ((1 / (k * ‖x‖) ^ 2 : ℝ) : ℂ) * ((k ^ 2 : ℝ) : ℂ) * Δ Y (radialUnit x) *
      Complex.re_add_im (v (k * ‖x‖)) +
    ((k ^ 2 : ℝ) : ℂ) * Y x * Complex.re_add_im (deriv (deriv v) (k * ‖x‖)) +
    ((k ^ 2 : ℝ) : ℂ) * ((2 / (k * ‖x‖) : ℝ) : ℂ) * Y x * Complex.re_add_im (deriv v (k * ‖x‖))

/-- Purely radial dimensionless Laplacian rescaling for $\psi(y) = v(k\|y\|)$. -/
theorem laplacian_radial_rescaled {v : ℝ → ℂ} {k : ℝ} {x : Vec3}
    (hk : k ≠ 0) (hx : x ≠ 0) (hv : ContDiffAt ℝ 2 v (k * ‖x‖)) :
    Δ (fun y : Vec3 ↦ v (k * ‖y‖)) x = ((k ^ 2 : ℝ) : ℂ) *
      (deriv (deriv v) (k * ‖x‖) + ((2 / (k * ‖x‖) : ℝ) : ℂ) * deriv v (k * ‖x‖)) := by
  simpa [InnerProductSpace.laplacian_const] using laplacian_radial_mul_angular_rescaled
    (Y := fun _ ↦ 1) hk hx hv contDiffAt_const (fun _ _ _ ↦ rfl)

/-- Equivalence between the 3D Coulomb Helmholtz equation and its dimensionless spherical-radial
form for $\psi(y) = v(k\|y\|) Y(y)$ with $\rho = k\|x\|$. -/
theorem schrodingerEq_coulomb_rescaled_iff {v : ℝ → ℂ} {Y : Vec3 → ℂ} {k γ : ℝ} {x : Vec3}
    (hk : k ≠ 0) (hx : x ≠ 0) (hv : ContDiffAt ℝ 2 v (k * ‖x‖))
    (hY : ContDiffAt ℝ 2 Y x) (hY_hom : ∀ (t : ℝ), 0 < t → ∀ y : Vec3, Y (t • y) = Y y) :
    Δ (fun y : Vec3 ↦ v (k * ‖y‖) * Y y) x +
        ((k ^ 2 - 2 * γ * k / ‖x‖ : ℝ) : ℂ) * (v (k * ‖x‖) * Y x) = 0 ↔
      (deriv (deriv v) (k * ‖x‖) + ((2 / (k * ‖x‖) : ℝ) : ℂ) * deriv v (k * ‖x‖)) * Y x +
        ((1 / (k * ‖x‖) ^ 2 : ℝ) : ℂ) * v (k * ‖x‖) * Δ Y (radialUnit x) +
        ((1 - 2 * γ / (k * ‖x‖) : ℝ) : ℂ) * (v (k * ‖x‖) * Y x) = 0 := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hk
  have hpot : ((k ^ 2 - 2 * γ * k / ‖x‖ : ℝ) : ℂ) =
      ((k ^ 2 : ℝ) : ℂ) * ((1 - 2 * γ / (k * ‖x‖) : ℝ) : ℂ) := by push_cast; field_simp [hk, hxn]
  rw [laplacian_radial_mul_angular_rescaled hk hx hv hY hY_hom, hpot,
    mul_assoc ((k ^ 2 : ℝ) : ℂ), ← mul_add, mul_eq_zero, or_iff_right hk2, add_assoc]

/-- Purely radial dimensionless Coulomb Schrödinger equivalence for $\psi(y) = v(k\|y\|)$. -/
theorem schrodingerEq_coulomb_radial_rescaled_iff {v : ℝ → ℂ} {k γ : ℝ} {x : Vec3}
    (hk : k ≠ 0) (hx : x ≠ 0) (hv : ContDiffAt ℝ 2 v (k * ‖x‖)) :
    Δ (fun y : Vec3 ↦ v (k * ‖y‖)) x +
        ((k ^ 2 - 2 * γ * k / ‖x‖ : ℝ) : ℂ) * v (k * ‖x‖) = 0 ↔
      deriv (deriv v) (k * ‖x‖) + ((2 / (k * ‖x‖) : ℝ) : ℂ) * deriv v (k * ‖x‖) +
        ((1 - 2 * γ / (k * ‖x‖) : ℝ) : ℂ) * v (k * ‖x‖) = 0 := by
  simpa [InnerProductSpace.laplacian_const] using schrodingerEq_coulomb_rescaled_iff
    (Y := fun _ ↦ 1) hk hx hv contDiffAt_const (fun _ _ _ ↦ rfl)

/-! ### 2. Probability Currents and Differential Cross-Section -/

private lemma star_cexp_I_mul_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj',
    show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  norm_num

private lemma probCurrent_mul_cexp_phase (hbar m : ℝ) {g : Vec3 → ℂ} {φ : Vec3 → ℝ} {w x : Vec3}
    (hg : DifferentiableAt ℝ g x) (hφ : HasFDerivAt φ (innerSL ℝ w) x) :
    probCurrent hbar m (fun y ↦ g y * Complex.exp (Complex.I * (φ y : ℂ))) x =
      probCurrent hbar m g x + ((hbar / m) * ‖g x‖ ^ 2) • w := by
  have hprod : HasFDerivAt (fun y ↦ g y * Complex.exp (Complex.I * (φ y : ℂ)))
      (g x • (Complex.exp (Complex.I * (φ x : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ w)))) +
        Complex.exp (Complex.I * (φ x : ℂ)) • fderiv ℝ g x) x :=
    hg.hasFDerivAt.mul (((Complex.ofRealCLM.hasFDerivAt.comp x hφ).const_mul Complex.I).cexp)
  ext i; rw [probCurrent_apply, hprod.fderiv, PiLp.add_apply, PiLp.smul_apply, probCurrent_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, Complex.ofRealCLM_apply,
    smul_eq_mul]
  have hg_sq : star (g x) * g x = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj']; norm_cast
  have hkey : star (g x * Complex.exp (Complex.I * (φ x : ℂ))) *
      (g x * (Complex.exp (Complex.I * (φ x : ℂ)) * (Complex.I * (w i : ℂ))) +
        Complex.exp (Complex.I * (φ x : ℂ)) * fderiv ℝ g x (EuclideanSpace.single i 1)) =
      star (g x) * fderiv ℝ g x (EuclideanSpace.single i 1) +
        Complex.I * ((‖g x‖ ^ 2 * w i : ℝ) : ℂ) := by
    rw [star_mul, Complex.ofReal_mul]
    linear_combination (star (g x) * g x * (Complex.I * (w i : ℂ)) +
      star (g x) * fderiv ℝ g x (EuclideanSpace.single i 1)) * star_cexp_I_mul_ofReal (φ x) +
      Complex.I * (w i : ℂ) * hg_sq
  rw [hkey]; simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul]; ring

private lemma probCurrent_real_mul (hbar m : ℝ) {a : Vec3 → ℝ} {f : Vec3 → ℂ} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    probCurrent hbar m (fun y ↦ (a y : ℂ) * f y) x = (a x ^ 2) • probCurrent hbar m f x := by
  have hprod : HasFDerivAt (fun y ↦ (a y : ℂ) * f y)
      ((a x : ℂ) • fderiv ℝ f x + f x • (Complex.ofRealCLM.comp (fderiv ℝ a x))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt).mul hf.hasFDerivAt
  ext i; rw [probCurrent_apply, hprod.fderiv, PiLp.smul_apply, probCurrent_apply, smul_eq_mul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  have hf_sq : star (f x) * f x = (‖f x‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj']
  have hkey : star ((a x : ℂ) * f x) *
      ((a x : ℂ) * fderiv ℝ f x (EuclideanSpace.single i 1) +
        f x * (fderiv ℝ a x (EuclideanSpace.single i 1) : ℂ)) =
      ((a x ^ 2 : ℝ) : ℂ) * (star (f x) * fderiv ℝ f x (EuclideanSpace.single i 1)) +
        ((a x * fderiv ℝ a x (EuclideanSpace.single i 1) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; push_cast
    linear_combination (a x : ℂ) * ((fderiv ℝ a x (EuclideanSpace.single i 1) : ℝ) : ℂ) * hf_sq
  rw [hkey]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]; ring

/-- Incident plane wave written as $e^{i\langle k\mathbf{e}_z, x\rangle}$. -/
theorem incidentPlaneWave3D_eq_cexp_inner (k : ℝ) (x : Vec3) :
    incidentPlaneWave3D k x = Complex.exp (Complex.I * (inner ℝ (k • unitZ) x : ℂ)) := by
  rw [incidentPlaneWave3D_def, real_inner_smul_left, inner_unitZ_left]

/-- Exact probability current $\mathbf{J}[\psi_{\mathrm{in}}](x) = (\hbar k / m)\mathbf{e}_z$. -/
theorem probCurrent_incidentPlaneWave3D (hbar m k : ℝ) (x : Vec3) :
    probCurrent hbar m (incidentPlaneWave3D k) x = (hbar * k / m) • unitZ := by
  have hφ : HasFDerivAt (fun y : Vec3 ↦ k * y 2) (innerSL ℝ (k • unitZ)) x :=
    (innerSL ℝ (k • unitZ)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp)
  have hfun : incidentPlaneWave3D k =
      fun y : Vec3 ↦ (1 : ℂ) * Complex.exp (Complex.I * ((k * y 2 : ℝ) : ℂ)) :=
    funext fun y ↦ by rw [incidentPlaneWave3D_def, one_mul]
  have hzero : probCurrent hbar m (fun _ : Vec3 ↦ (1 : ℂ)) x = 0 := by ext i; simp
  rw [hfun, probCurrent_mul_cexp_phase hbar m (differentiableAt_const 1) hφ, hzero, zero_add,
    norm_one, one_pow, mul_one, smul_smul]; congr 1; ring

/-- Magnitude $\|\mathbf{J}[\psi_{\mathrm{in}}](x)\| = \hbar k / m$ for $\hbar, k \ge 0 < m$. -/
theorem norm_probCurrent_incidentPlaneWave3D {hbar m k : ℝ}
    (hhbar : 0 ≤ hbar) (hm : 0 < m) (hk : 0 ≤ k) (x : Vec3) :
    ‖probCurrent hbar m (incidentPlaneWave3D k) x‖ = hbar * k / m := by
  rw [probCurrent_incidentPlaneWave3D, norm_smul, norm_unitZ, mul_one,
    Real.norm_of_nonneg (div_nonneg (mul_nonneg hhbar hk) hm.le)]

/-- Exact decomposition of $\mathbf{J}[\psi_{\mathrm{scat}}]$ for differentiable $f$. -/
theorem probCurrent_sphericalScatteredWave3D_eq {hbar m k : ℝ} {f : Vec3 → ℂ} {x : Vec3}
    (hx : x ≠ 0) (hf : DifferentiableAt ℝ f x) :
    probCurrent hbar m (sphericalScatteredWave3D k f) x =
      ((hbar * k / m) * (‖f x‖ ^ 2 / ‖x‖ ^ 2)) • radialUnit x +
        (1 / ‖x‖ ^ 2) • probCurrent hbar m f x := by
  have ha : DifferentiableAt ℝ (fun y : Vec3 ↦ ‖y‖⁻¹) x :=
    (hasFDerivAt_norm_vec3 hx).differentiableAt.inv (norm_ne_zero_iff.mpr hx)
  have hφ : HasFDerivAt (fun y : Vec3 ↦ k * ‖y‖) (innerSL ℝ (k • radialUnit x)) x :=
    ((hasFDerivAt_norm_vec3 hx).const_mul k).congr_fderiv (by ext v; simp [smul_apply])
  have hfun : sphericalScatteredWave3D k f = fun y : Vec3 ↦
      (((‖y‖⁻¹ : ℝ) : ℂ) * f y) * Complex.exp (Complex.I * ((k * ‖y‖ : ℝ) : ℂ)) :=
    funext fun y ↦ by rw [sphericalScatteredWave3D_def]; push_cast; ring
  have hg_diff : DifferentiableAt ℝ (fun y : Vec3 ↦ ((‖y‖⁻¹ : ℝ) : ℂ) * f y) x :=
    (Complex.ofRealCLM.differentiableAt.comp x ha).mul hf
  rw [hfun, probCurrent_mul_cexp_phase hbar m hg_diff hφ, probCurrent_real_mul hbar m ha hf,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, smul_smul, add_comm]
  congr 2 <;> ring

private lemma inner_probCurrent_eq (hbar m : ℝ) (ψ : Vec3 → ℂ) (x v : Vec3) :
    inner ℝ (probCurrent hbar m ψ x) v = (hbar / m) * (star (ψ x) * fderiv ℝ ψ x v).im := by
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i 1 := by
    ext j; rw [Fin.sum_univ_three]; fin_cases j <;> simp [EuclideanSpace.single]
  have hfderiv : fderiv ℝ ψ x v =
      ∑ i : Fin 3, ((v i : ℝ) : ℂ) * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Complex.real_smul]
  rw [PiLp.inner_apply, hfderiv, Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.conj_to_real, probCurrent_apply]
  conv_rhs => rw [show star (ψ x) * (((v i : ℝ) : ℂ) * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
    ((v i : ℝ) : ℂ) * (star (ψ x) * fderiv ℝ ψ x (EuclideanSpace.single i 1)) by ring,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

/-- Exact radial projection of $\mathbf{J}[\psi_{\mathrm{scat}}]$ for $0$-homogeneous $f$. -/
theorem inner_probCurrent_sphericalScatteredWave3D_radialUnit {hbar m k : ℝ} {f : Vec3 → ℂ}
    {x : Vec3} (hx : x ≠ 0) (hf : DifferentiableAt ℝ f x)
    (hf_hom : ∀ t : ℝ, 0 < t → f (t • x) = f x) :
    inner ℝ (probCurrent hbar m (sphericalScatteredWave3D k f) x) (radialUnit x) =
      (hbar * k / m) * (‖f x‖ ^ 2 / ‖x‖ ^ 2) := by
  rw [probCurrent_sphericalScatteredWave3D_eq hx hf, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_radialUnit hx, inner_probCurrent_eq,
    radialUnit_def, map_smul, fderiv_self_zero_of_radially_homogeneous hf hf_hom]; simp

/-- Full vector $\mathcal{O}(1 / \|x\|^3)$ remainder bound for $\mathbf{J}[\psi_{\mathrm{scat}}]$
when $f$ is $C^1$ and homogeneous of degree $0$ on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem isBigO_probCurrent_sphericalScatteredWave3D_sub (hbar m k : ℝ) {f : Vec3 → ℂ}
    (hf_cd : ContDiffOn ℝ 1 f ({0}ᶜ : Set Vec3))
    (hf_hom : ∀ (t : ℝ), 0 < t → ∀ y : Vec3, f (t • y) = f y) :
    (fun x : Vec3 ↦ probCurrent hbar m (sphericalScatteredWave3D k f) x -
      ((hbar * k / m) * (‖f x‖ ^ 2 / ‖x‖ ^ 2)) • radialUnit x)
      =O[cobounded Vec3] fun x : Vec3 ↦ 1 / ‖x‖ ^ 3 := by
  have hsphere_sub : sphere (0 : Vec3) 1 ⊆ ({0}ᶜ : Set Vec3) := fun ω hω h0 ↦ by
    rw [mem_singleton_iff] at h0; simp [h0] at hω
  obtain ⟨Cf, hCf⟩ := (isCompact_sphere (0 : Vec3) 1).exists_bound_of_continuousOn
    (hf_cd.continuousOn.mono hsphere_sub)
  obtain ⟨Cdf, hCdf⟩ := (isCompact_sphere (0 : Vec3) 1).exists_bound_of_continuousOn
    ((hf_cd.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).mono hsphere_sub)
  let B : ℝ := |hbar / m| * max Cf 0 * max Cdf 0
  rw [Asymptotics.isBigO_iff]; refine ⟨3 * B, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with x hx1
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
  have hx : x ≠ 0 := norm_pos_iff.mp hxpos
  rw [probCurrent_sphericalScatteredWave3D_eq hx
    ((hf_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt one_ne_zero),
    add_sub_cancel_left]
  have hrad_mem : radialUnit x ∈ sphere (0 : Vec3) 1 := by simp [norm_radialUnit hx]
  have hfx_le : ‖f x‖ ≤ max Cf 0 := by
    rw [show f x = f (radialUnit x) by
      simpa [radialUnit_def] using (hf_hom ‖x‖⁻¹ (inv_pos.mpr hxpos) x).symm]
    exact (hCf (radialUnit x) hrad_mem).trans (le_max_left _ _)
  have hfderiv_scale : fderiv ℝ f x = ‖x‖⁻¹ • fderiv ℝ f (radialUnit x) := by
    have hf_rad_diff : DifferentiableAt ℝ f (‖x‖⁻¹ • x) := by
      rw [← radialUnit_def]
      exact (hf_cd.contDiffAt (isOpen_compl_singleton.mem_nhds
        (hsphere_sub hrad_mem))).differentiableAt one_ne_zero
    have hcomp_fd := hf_rad_diff.hasFDerivAt.comp x
      ((ContinuousLinearMap.id ℝ Vec3).hasFDerivAt.const_smul ‖x‖⁻¹)
    rw [show (f ∘ fun y : Vec3 ↦ ‖x‖⁻¹ • y) = f from funext (hf_hom ‖x‖⁻¹ (inv_pos.mpr hxpos))]
      at hcomp_fd
    rw [hcomp_fd.fderiv]; ext v; simp [radialUnit_def]
  have hfderiv_le : ‖fderiv ℝ f x‖ ≤ max Cdf 0 / ‖x‖ := by
    rw [hfderiv_scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_eq_one_div,
      div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right ((hCdf (radialUnit x) hrad_mem).trans (le_max_left _ _))
      hxpos.le
  have hcoord : ∀ i : Fin 3, |probCurrent hbar m f x i| ≤ B / ‖x‖ := fun i ↦ by
    rw [probCurrent_apply, abs_mul]
    have him_le : |(star (f x) * fderiv ℝ f x (EuclideanSpace.single i 1)).im| ≤
        max Cf 0 * (max Cdf 0 / ‖x‖) := (Complex.abs_im_le_norm _).trans <| by
      rw [norm_mul, norm_star]
      exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans
        (by simpa using mul_le_mul hfx_le hfderiv_le (norm_nonneg _) (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left him_le (abs_nonneg _)).trans_eq (by dsimp only [B]; ring)
  have hJ_le : ‖probCurrent hbar m f x‖ ≤ 3 * B / ‖x‖ := by
    have hsq : ‖probCurrent hbar m f x‖ ^ 2 ≤ (3 * B / ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs]
      have hd : (3 * B / ‖x‖) ^ 2 - 3 * (B / ‖x‖) ^ 2 = 6 * (B / ‖x‖) ^ 2 := by ring
      linarith [pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2,
        pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2,
        pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2, sq_nonneg (B / ‖x‖)]
    have hB_nn : 0 ≤ 3 * B / ‖x‖ := by dsimp only [B]; positivity
    nlinarith [norm_nonneg (probCurrent hbar m f x)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ‖x‖ ^ 2),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ‖x‖ ^ 3)]
  exact (mul_le_mul_of_nonneg_left hJ_le (by positivity)).trans_eq (by field_simp [hxpos.ne'])

/-- Differential cross-section flux ratio identity for $\hbar, m, k > 0$ and $x \neq 0$. -/
theorem differentialCrossSection_eq_norm_sq {hbar m k : ℝ} {f : Vec3 → ℂ} {x : Vec3}
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : 0 < k) (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f x) (hf_hom : ∀ t : ℝ, 0 < t → f (t • x) = f x) :
    inner ℝ (probCurrent hbar m (sphericalScatteredWave3D k f) x) (radialUnit x) *
        (k * ‖x‖) ^ 2 / (k ^ 2 * ‖probCurrent hbar m (incidentPlaneWave3D k) x‖) = ‖f x‖ ^ 2 := by
  rw [inner_probCurrent_sphericalScatteredWave3D_radialUnit hx hf hf_hom,
    norm_probCurrent_incidentPlaneWave3D hhbar.le hm hk.le x]
  field_simp [hhbar.ne', hm.ne', hk.ne', norm_ne_zero_iff.mpr hx]

/-! ### 3. Momentum Transfer, Born Approximation, Yukawa Screening, and Forward Divergence -/

/-- Squared norm of elastic momentum transfer for $\|\mathbf{k}\| = \|\mathbf{k}'\| = k$. -/
theorem norm_sq_momentum_transfer {kVec kVec' : Vec3} {k θ : ℝ}
    (hk : ‖kVec‖ = k) (hk' : ‖kVec'‖ = k) (hinner : inner ℝ kVec kVec' = k ^ 2 * Real.cos θ) :
    ‖kVec - kVec'‖ ^ 2 = 4 * k ^ 2 * Real.sin (θ / 2) ^ 2 := by
  have hang := angularVar_eq_two_mul_sin_sq θ
  rw [angularVar_def] at hang; rw [norm_sub_sq_real, hk, hk', hinner]; nlinarith

/-- Norm of elastic momentum transfer: $\|\mathbf{k} - \mathbf{k}'\| = 2 k |\sin(\theta / 2)|$. -/
theorem norm_momentum_transfer_abs {kVec kVec' : Vec3} {k θ : ℝ} (hk0 : 0 ≤ k)
    (hk : ‖kVec‖ = k) (hk' : ‖kVec'‖ = k) (hinner : inner ℝ kVec kVec' = k ^ 2 * Real.cos θ) :
    ‖kVec - kVec'‖ = 2 * k * |Real.sin (θ / 2)| := by
  have hsq : ‖kVec - kVec'‖ ^ 2 = (2 * k * |Real.sin (θ / 2)|) ^ 2 := by
    rw [norm_sq_momentum_transfer hk hk' hinner, mul_pow, mul_pow, sq_abs]; ring
  have hrhs : 0 ≤ 2 * k * |Real.sin (θ / 2)| := by positivity
  nlinarith [norm_nonneg (kVec - kVec')]

/-- Momentum transfer $\|\mathbf{k} - \mathbf{k}'\| = 2 k \sin(\theta / 2)$ on $[0, \pi]$. -/
theorem norm_momentum_transfer {kVec kVec' : Vec3} {k θ : ℝ} (hk0 : 0 ≤ k) (hθ : θ ∈ Icc 0 π)
    (hk : ‖kVec‖ = k) (hk' : ‖kVec'‖ = k) (hinner : inner ℝ kVec kVec' = k ^ 2 * Real.cos θ) :
    ‖kVec - kVec'‖ = 2 * k * Real.sin (θ / 2) := by
  rw [norm_momentum_transfer_abs hk0 hk hk' hinner, abs_of_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))]

/-- Spherical specialization $\|k\mathbf{e}_z - k\mathbf{e}_r(x)\| = 2 k \sin(\theta / 2)$. -/
theorem norm_momentum_transfer_unitZ_radialUnit {k θ : ℝ} {x : Vec3}
    (hk : 0 ≤ k) (hθ : θ ∈ Icc 0 π) (hx : x ≠ 0) (hz : x 2 = ‖x‖ * Real.cos θ) :
    ‖k • unitZ - k • radialUnit x‖ = 2 * k * Real.sin (θ / 2) := by
  refine norm_momentum_transfer hk hθ
    (by rw [norm_smul, norm_unitZ, mul_one, Real.norm_of_nonneg hk])
    (by rw [norm_smul, norm_radialUnit hx, mul_one, Real.norm_of_nonneg hk]) ?_
  rw [real_inner_smul_left, real_inner_smul_right, radialUnit_def, real_inner_smul_right,
    inner_unitZ_left, hz]; field_simp [norm_ne_zero_iff.mpr hx]

/-- Three-dimensional radial Fourier sine reduction of the first-order Born amplitude. -/
theorem born_radial_fourier_reduction (m hbar : ℝ) {V : ℝ → ℝ}
    (hV : Integrable (fun x : Vec3 ↦ (V ‖x‖ : ℂ)) volume) {qVec : Vec3} (hq : qVec ≠ 0) :
    -((2 * m / (4 * π * hbar ^ 2) : ℝ) : ℂ) *
        (∫ x : Vec3, Complex.exp (-Complex.I * (inner ℝ x qVec : ℂ)) * (V ‖x‖ : ℂ)) =
      -(((2 * m / (hbar ^ 2 * ‖qVec‖)) *
        ∫ r in Ioi (0 : ℝ), V r * r * Real.sin (‖qVec‖ * r) : ℝ) : ℂ) := by
  have hqn : ‖qVec‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [MeasureTheory.fourierPhys_radial_finThree (g := fun r ↦ (V r : ℂ)) hV hq]
  have hcongr : (∫ r in Ioi (0 : ℝ), (V r : ℂ) * (Real.sin (r * ‖qVec‖) : ℂ) * (r : ℂ)) =
      ∫ r in Ioi (0 : ℝ), ((V r * r * Real.sin (‖qVec‖ * r) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [mul_comm r ‖qVec‖]; push_cast; ring
  have hreal : (∫ r in Ioi (0 : ℝ), ((V r * r * Real.sin (‖qVec‖ * r) : ℝ) : ℂ)) =
      ((∫ r in Ioi (0 : ℝ), V r * r * Real.sin (‖qVec‖ * r) : ℝ) : ℂ) := integral_ofReal
  have hpref : -((2 * m / (4 * π * hbar ^ 2) : ℝ) : ℂ) * ((4 * π / ‖qVec‖ : ℝ) : ℂ) =
      -((2 * m / (hbar ^ 2 * ‖qVec‖) : ℝ) : ℂ) := by
    exact_mod_cast (by field_simp [Real.pi_ne_zero, hqn] :
      -(2 * m / (4 * π * hbar ^ 2)) * (4 * π / ‖qVec‖) = -(2 * m / (hbar ^ 2 * ‖qVec‖)))
  rw [hcongr, hreal, ← mul_assoc, hpref, Complex.ofReal_mul, neg_mul]

private lemma integrable_radial_vec3_of_Ioi {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun r : ℝ ↦ r ^ 2 * g r) (Ioi 0) volume) :
    Integrable (fun x : Vec3 ↦ (g ‖x‖ : ℂ)) volume := by
  have : Nontrivial Vec3 := ⟨⟨unitZ, 0, fun h ↦ by simpa [h] using norm_unitZ⟩⟩
  have hcomp_meas : Measurable fun x : Vec3 ↦ (g ‖x‖ : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (hg_meas.comp continuous_norm.measurable)
  refine ⟨hcomp_meas.aestronglyMeasurable, ?_⟩
  change ∫⁻ x : Vec3, ‖(g ‖x‖ : ℂ)‖ₑ < ⊤
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hcomp_meas.eNorm,
    finrank_euclideanSpace_fin]
  have hinner : ∀ u : sphere (0 : Vec3) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * ‖(g ‖r • (u : Vec3)‖ : ℂ)‖ₑ) =
        ∫⁻ r in Ioi (0 : ℝ), ‖r ^ 2 * g r‖ₑ := fun u ↦
    setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one,
        show 3 - 1 = 2 by rfl, ← Real.eNorm_eq_ofReal (sq_nonneg r),
        show ‖(g r : ℂ)‖ₑ = ‖g r‖ₑ by simp [eNorm_eq_nnNorm], ← eNorm_mul]
  simp_rw [hinner]; rw [MeasureTheory.lintegral_const, Measure.toSphere_apply_univ]
  exact ENNReal.mul_lt_top hg_int.hasFiniteIntegral
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)

/-- Three-dimensional radial power-law sine integral for $2 < \alpha < 3$ and $q > 0$, matching
$\pi^{\alpha - 3/2}\frac{\Gamma((3 - \alpha) / 2)}{\Gamma(\alpha / 2)}(2\pi / q)^{3 - \alpha}$. -/
theorem radial_fourier_powerLaw_Ioo {α q : ℝ} (hα : α ∈ Ioo 2 3) (hq : 0 < q) :
    (4 * π / q) * ∫ r in Ioi (0 : ℝ), r ^ (-α) * r * Real.sin (q * r) =
      π ^ (α - 3 / 2) * (Real.Gamma ((3 - α) / 2) / Real.Gamma (α / 2)) *
        (2 * π / q) ^ (3 - α) := by
  have hβ : α - 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ x ^ (-((α - 2) + 1)) • Real.sin x) 0 hq
  rw [mul_zero, smul_eq_mul, TauCeti.integral_Ioi_rpow_mul_sin hβ] at hsub
  simp only [smul_eq_mul] at hsub
  have hlhs : (∫ r in Ioi (0 : ℝ), (q * r) ^ (-((α - 2) + 1)) * Real.sin (q * r)) =
      q ^ (1 - α) * ∫ r in Ioi (0 : ℝ), r ^ (-α) * r * Real.sin (q * r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hr1 : r ^ (-α) * r = r ^ (1 - α) := by
      calc r ^ (-α) * r = r ^ (-α) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (1 - α) := by rw [← Real.rpow_add hr]; congr 1; ring
    rw [show -((α - 2) + 1) = 1 - α by ring, Real.mul_rpow hq.le hr.le, ← hr1]; ring
  rw [hlhs, show α - 2 + 1 = α - 1 by ring] at hsub
  have hs_pos : 0 < (α - 1) / 2 := by linarith [hα.1]
  have hdup := Real.Gamma_mul_Gamma_add_half_of_pos hs_pos
  rw [show (α - 1) / 2 + 1 / 2 = α / 2 by ring, show 2 * ((α - 1) / 2) = α - 1 by ring,
    show 1 - (α - 1) = 2 - α by ring] at hdup
  have hrefl := Real.Gamma_mul_Gamma_one_sub ((3 - α) / 2)
  rw [show 1 - (3 - α) / 2 = (α - 1) / 2 by ring,
    show π * ((3 - α) / 2) = π / 2 - π * (α - 2) / 2 by ring, Real.sin_pi_div_two_sub] at hrefl
  have hcos_ne : Real.cos (π * (α - 2) / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hα.1, Real.pi_pos], by nlinarith [hα.2, Real.pi_pos]⟩).ne'
  have hint_val : (∫ r in Ioi (0 : ℝ), r ^ (-α) * r * Real.sin (q * r)) =
      (q ^ (1 - α))⁻¹ * (q⁻¹ * ((Real.Gamma (α - 1))⁻¹ *
        (π / (2 * Real.cos (π * (α - 2) / 2))))) := by
    rw [← hsub, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hq _).ne']
  have hq_pow : (q ^ (1 - α))⁻¹ * q⁻¹ / q = q ^ (α - 3) := by
    rw [← Real.rpow_neg hq.le, ← Real.rpow_neg_one q, div_eq_mul_inv, ← Real.rpow_neg_one q,
      ← Real.rpow_add hq, ← Real.rpow_add hq]; congr 1; ring
  have hrhs_pow : π ^ (α - 3 / 2) * (2 * π / q) ^ (3 - α) =
      π * √π * (2 * 2 ^ (2 - α)) * q ^ (α - 3) := by
    rw [show 2 * π / q = 2 * π * q⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hq.le),
      Real.mul_rpow zero_le_two Real.pi_pos.le, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le,
      show 3 - α = 1 + (2 - α) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
    have hpi : π ^ (α - 3 / 2) * π ^ (1 + (2 - α)) = π * √π := by
      rw [← Real.rpow_add Real.pi_pos, show α - 3 / 2 + (1 + (2 - α)) = 1 + 1 / 2 by ring,
        Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [show -(1 + (2 - α)) = α - 3 by ring]
    linear_combination (2 * 2 ^ (2 - α)) * q ^ (α - 3) * hpi
  have hGamma_ratio : Real.Gamma ((3 - α) / 2) / Real.Gamma (α / 2) =
      (π / Real.cos (π * (α - 2) / 2)) / (Real.Gamma (α - 1) * 2 ^ (2 - α) * √π) := by
    rw [show Real.Gamma ((3 - α) / 2) / Real.Gamma (α / 2) =
      (Real.Gamma ((3 - α) / 2) * Real.Gamma ((α - 1) / 2)) /
        (Real.Gamma ((α - 1) / 2) * Real.Gamma (α / 2)) by
          field_simp [(Real.Gamma_pos_of_pos hs_pos).ne',
            (Real.Gamma_pos_of_pos (by linarith [hα.1] : 0 < α / 2)).ne'], hrefl, hdup]
  rw [hint_val, show π ^ (α - 3 / 2) * (Real.Gamma ((3 - α) / 2) / Real.Gamma (α / 2)) *
        (2 * π / q) ^ (3 - α) = (π ^ (α - 3 / 2) * (2 * π / q) ^ (3 - α)) *
        (Real.Gamma ((3 - α) / 2) / Real.Gamma (α / 2)) by ring, hrhs_pow, hGamma_ratio]
  have hstep : 4 * π / q * ((q ^ (1 - α))⁻¹ * (q⁻¹ * ((Real.Gamma (α - 1))⁻¹ *
      (π / (2 * Real.cos (π * (α - 2) / 2)))))) =
      4 * π * ((q ^ (1 - α))⁻¹ * q⁻¹ / q) * ((Real.Gamma (α - 1))⁻¹ *
        (π / (2 * Real.cos (π * (α - 2) / 2)))) := by ring
  rw [hstep, hq_pow]; field_simp [hcos_ne, (Real.Gamma_pos_of_pos (by linarith [hα.1] :
    0 < α - 1)).ne', (Real.rpow_pos_of_pos zero_lt_two (2 - α)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']; norm_num

/-- Integrability of the Yukawa potential $V_\mu(\|x\|)$ on $\mathbb{R}^3$ for $\mu > 0$. -/
theorem integrable_yukawaPotential_vec3 (A : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun x : Vec3 ↦ (yukawaPotential A μ ‖x‖ : ℂ)) volume := by
  have hmeas : Measurable (yukawaPotential A μ) := by
    rw [funext (yukawaPotential_def A μ)]; fun_prop
  have hexp_int : IntegrableOn (fun r : ℝ ↦ A * (r ^ ((2 : ℝ) - 1) * Real.exp (-(μ * r))))
      (Ioi 0) volume := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_two hμ).const_mul A
  refine integrable_radial_vec3_of_Ioi hmeas (hexp_int.congr_fun (fun r (hr : 0 < r) ↦ ?_)
    measurableSet_Ioi)
  dsimp only; rw [yukawaPotential_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  field_simp [hr.ne']

/-- Exact 3D Born amplitude for the Yukawa potential with $\mu > 0$ and $\mathbf{q} \neq 0$. -/
theorem born_yukawaPotential_eq (m hbar A : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {qVec : Vec3} (hq : qVec ≠ 0) :
    -((2 * m / (4 * π * hbar ^ 2) : ℝ) : ℂ) *
      (∫ x : Vec3, Complex.exp (-Complex.I * (inner ℝ x qVec : ℂ)) *
        (yukawaPotential A μ ‖x‖ : ℂ)) =
      -(((2 * m * A / (hbar ^ 2 * (‖qVec‖ ^ 2 + μ ^ 2))) : ℝ) : ℂ) := by
  set q := ‖qVec‖
  have hq_pos : 0 < q := norm_pos_iff.mpr hq
  rw [born_radial_fourier_reduction m hbar (integrable_yukawaPotential_vec3 A hμ) hq]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ Real.exp (-(x * (μ / q))) * Real.sin x) 0 hq_pos
  rw [mul_zero, smul_eq_mul, TauCeti.integral_Ioi_exp_neg_mul_mul_sin (div_pos hμ hq_pos)] at hsub
  have hrad : (∫ r in Ioi (0 : ℝ), yukawaPotential A μ r * r * Real.sin (q * r)) =
      A * q / (q ^ 2 + μ ^ 2) := by
    have hlhs : (∫ r in Ioi (0 : ℝ), yukawaPotential A μ r * r * Real.sin (q * r)) =
        A * ∫ x in Ioi (0 : ℝ), Real.exp (-(q * x * (μ / q))) * Real.sin (q * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
        rw [yukawaPotential_def, show -μ * r = -(q * r * (μ / q)) by field_simp [hq_pos.ne']]
        field_simp [hr.ne']
    rw [hlhs, hsub]; field_simp [hq_pos.ne', (by positivity : q ^ 2 + μ ^ 2 ≠ 0)]
  rw [hrad]; congr 1
  exact_mod_cast (by field_simp [hq_pos.ne', (by positivity : q ^ 2 + μ ^ 2 ≠ 0)] :
    2 * m / (hbar ^ 2 * q) * (A * q / (q ^ 2 + μ ^ 2)) =
      2 * m * A / (hbar ^ 2 * (q ^ 2 + μ ^ 2)))

/-- Distributional $\mu \to 0^+$ limit of the screened Coulomb ($\alpha = 1$) 3D Fourier integral,
matching $\pi^{1 - 3/2}(\Gamma(1) / \Gamma(1 / 2))(2\pi / \|\mathbf{q}\|)^2$. -/
theorem tendsto_fourier_coulomb_yukawa_damped {qVec : Vec3} (hq : qVec ≠ 0) :
    Tendsto (fun μ : ℝ ↦ ∫ x : Vec3, Complex.exp (-Complex.I * (inner ℝ x qVec : ℂ)) *
        ((‖x‖ ^ (-(1 : ℝ)) * Real.exp (-μ * ‖x‖) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (((π ^ ((1 : ℝ) - 3 / 2) * (Real.Gamma ((3 - 1) / 2) / Real.Gamma (1 / 2)) *
        (2 * π / ‖qVec‖) ^ (3 - (1 : ℝ)) : ℝ) : ℂ))) := by
  have hqn : ‖qVec‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have htarget : π ^ ((1 : ℝ) - 3 / 2) * (Real.Gamma ((3 - 1) / 2) / Real.Gamma (1 / 2)) *
      (2 * π / ‖qVec‖) ^ (3 - (1 : ℝ)) = 4 * π / (‖qVec‖ ^ 2 + (0 : ℝ) ^ 2) := by
    have h1 : π ^ ((1 : ℝ) - 3 / 2) = (√π)⁻¹ := by
      rw [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg Real.pi_pos.le,
        ← Real.sqrt_eq_rpow]
    rw [h1, show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.Gamma_one,
      show 3 - (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hqn]; rw [Real.sq_sqrt Real.pi_pos.le]; ring
  rw [htarget]
  have hcont : ContinuousAt (fun μ : ℝ ↦ ((4 * π / (‖qVec‖ ^ 2 + μ ^ 2) : ℝ) : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
        (by positivity [pow_pos (norm_pos_iff.mpr hq) 2]))
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  have hyuk := born_yukawaPotential_eq 1 1 1 hμ hq
  have hfac : (-((2 * (1 : ℝ) / (4 * π * (1 : ℝ) ^ 2) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (by positivity : (2 * (1 : ℝ) / (4 * π * (1 : ℝ) ^ 2)) ≠ 0)
  have hint_eq : (∫ x : Vec3, Complex.exp (-Complex.I * (inner ℝ x qVec : ℂ)) *
      (yukawaPotential 1 μ ‖x‖ : ℂ)) = ((4 * π / (‖qVec‖ ^ 2 + μ ^ 2) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hfac; rw [hyuk]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [← hint_eq]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [yukawaPotential_def, Real.rpow_neg_one, one_div]

/-- Zero-screening limit $\mu \to 0^+$ of the real Yukawa Born amplitude at
$q = 2 k |\sin(\theta / 2)|$, recovering $f_{\mathrm{Born}}(\theta)$. -/
theorem tendsto_born_yukawa_real_nhdsGT_zero {m A hbar k θ : ℝ}
    (hhbar : hbar ≠ 0) (hk : k ≠ 0) (hθ : Real.sin (θ / 2) ≠ 0) :
    Tendsto (fun μ : ℝ ↦
      -(2 * m * A / (hbar ^ 2 * ((2 * k * |Real.sin (θ / 2)|) ^ 2 + μ ^ 2))))
      (𝓝[>] 0) (𝓝 (bornAmplitude k (sommerfeldParam m A hbar k) θ)) := by
  have hdenom0 : hbar ^ 2 * ((2 * k * |Real.sin (θ / 2)|) ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
    rw [mul_pow, sq_abs]; positivity [pow_pos (abs_pos.mpr hhbar) 2, pow_pos (abs_pos.mpr hk) 2,
      pow_pos (abs_pos.mpr hθ) 2]
  have hcont : ContinuousAt (fun μ : ℝ ↦
      -(2 * m * A / (hbar ^ 2 * ((2 * k * |Real.sin (θ / 2)|) ^ 2 + μ ^ 2)))) 0 :=
    ContinuousAt.neg (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2))) hdenom0)
  have hval : -(2 * m * A / (hbar ^ 2 * ((2 * k * |Real.sin (θ / 2)|) ^ 2 + (0 : ℝ) ^ 2))) =
      bornAmplitude k (sommerfeldParam m A hbar k) θ := by
    rw [bornAmplitude_def, sommerfeldParam_def, mul_pow, sq_abs]; field_simp [hhbar, hk, hθ]; ring
  rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Zero-screening limit $\mu \to 0^+$ of the 3D Yukawa Born integral at
$\|\mathbf{q}\| = 2 k |\sin(\theta / 2)|$, recovering $f_{\mathrm{Born}}(\theta)$. -/
theorem tendsto_born_yukawa_nhdsGT_zero {m A hbar k θ : ℝ} (hhbar : hbar ≠ 0) (hk : k ≠ 0)
    (hθ : Real.sin (θ / 2) ≠ 0) {qVec : Vec3} (hq : ‖qVec‖ = 2 * k * |Real.sin (θ / 2)|) :
    Tendsto (fun μ : ℝ ↦ -((2 * m / (4 * π * hbar ^ 2) : ℝ) : ℂ) *
      ∫ x : Vec3, Complex.exp (-Complex.I * (inner ℝ x qVec : ℂ)) * (yukawaPotential A μ ‖x‖ : ℂ))
      (𝓝[>] 0) (𝓝 (bornAmplitude k (sommerfeldParam m A hbar k) θ : ℂ)) := by
  have hq_ne : qVec ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hq
    exact mul_ne_zero (mul_ne_zero two_ne_zero hk) (abs_ne_zero.mpr hθ) hq.symm
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_born_yukawa_real_nhdsGT_zero hhbar hk hθ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  rw [Function.comp_apply, Complex.ofReal_neg, ← hq, born_yukawaPotential_eq m hbar A hμ hq_ne]

/-- The square of the first-order Born amplitude equals the Rutherford cross-section. -/
theorem bornAmplitude_sq (k γ θ : ℝ) :
    bornAmplitude k γ θ ^ 2 = rutherfordCrossSection k γ θ := by
  rw [bornAmplitude_def, rutherfordCrossSection_def]; ring

/-- The modulus squared of the exact Rutherford amplitude equals the Rutherford cross-section. -/
theorem norm_sq_rutherfordAmplitude (k γ θ : ℝ) :
    ‖rutherfordAmplitude k γ θ‖ ^ 2 = rutherfordCrossSection k γ θ := by
  rw [rutherfordAmplitude_def, norm_mul, norm_neg, norm_coulombPhaseFactor, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, rutherfordCrossSection_def]; ring

/-- Forward divergence of the Born amplitude as $\theta \to 0$ for $k, \gamma \neq 0$. -/
theorem tendsto_abs_bornAmplitude_nhdsNE_zero {k γ : ℝ} (hk : k ≠ 0) (hγ : γ ≠ 0) :
    Tendsto (fun θ : ℝ ↦ |bornAmplitude k γ θ|) (𝓝[≠] 0) atTop := by
  have hsin_tendsto : Tendsto (fun θ : ℝ ↦ 2 * |k| * Real.sin (θ / 2) ^ 2)
      (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hc : Continuous fun θ : ℝ ↦ 2 * |k| * Real.sin (θ / 2) ^ 2 := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [sdiff_mem_nhdsWithin_compl
        (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos) {0}] with θ ⟨hθ_Ioo, hθ_ne⟩
      have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
        rcases lt_or_gt_of_ne (mem_singleton_iff.not.mp hθ_ne) with hlt | hgt
        · have h := Real.sin_pos_of_pos_of_lt_pi (x := -(θ / 2)) (by linarith)
            (by linarith [hθ_Ioo.1, Real.pi_pos])
          rw [Real.sin_neg] at h; linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [hθ_Ioo.2, Real.pi_pos])).ne'
      exact mul_pos (mul_pos zero_lt_two (abs_pos.mpr hk)) (sq_pos_of_ne_zero hsin_ne)
  refine (Filter.Tendsto.const_mul_atTop (abs_pos.mpr hγ)
    (tendsto_inv_nhdsGT_zero.comp hsin_tendsto)).congr fun θ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [bornAmplitude_def, abs_neg, abs_div, abs_mul, abs_mul,
    show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two,
    show |Real.sin (θ / 2) ^ 2| = Real.sin (θ / 2) ^ 2 from abs_of_nonneg (sq_nonneg _)]; ring

/-- Forward divergence of the differential Rutherford cross-section as $\theta \to 0$. -/
theorem tendsto_rutherfordCrossSection_nhdsNE_zero {k γ : ℝ} (hk : k ≠ 0) (hγ : γ ≠ 0) :
    Tendsto (fun θ : ℝ ↦ rutherfordCrossSection k γ θ) (𝓝[≠] 0) atTop := by
  refine ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_abs_bornAmplitude_nhdsNE_zero hk hγ)).congr fun θ ↦ ?_
  dsimp only [Function.comp_apply]; rw [sq_abs, bornAmplitude_sq]

end Papers.arxiv_2211_14113

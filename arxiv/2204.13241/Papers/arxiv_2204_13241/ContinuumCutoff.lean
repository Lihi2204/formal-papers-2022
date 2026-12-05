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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Continuum Truncated Radial Pair-Correlation Structure Factor

Formalization (under standard Lean axioms) of the continuum isotropic static structure factor
truncated at real-space pair-cutoff radius $r_{\mathrm{cut}}$, its 3D spherical-shell Fourier
representation, closed-form excluded-volume expression, and sharp-cutoff negativity witness in
`namespace Papers.arxiv_2204_13241` from Shaswat Mohanty, Christopher B. Cooper, Hui Wang,
Mengning Liang, and Wei Cai, *Computational Approaches to Model X-ray Photon Correlation
Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`, Section 3.1).

## Main declarations

- `truncatedIsotropicStructureFactor`, `truncatedIsotropicStructureFactor_def`,
  `truncatedIsotropicStructureFactor_zero_cutoff`,
  `truncatedIsotropicStructureFactor_zero_density`,
  `truncatedIsotropicStructureFactor_const_one`, `truncatedIsotropicStructureFactor_eq_sin_div`:
  continuum truncated radial structure factor
  $1 + 4\pi\rho_0\int_0^{r_{\mathrm{cut}}} r^2(g(r) - 1)\,\mathrm{sinc}(qr)\,\mathrm{d}r$
  and elementary special cases.
- `spatialFourierTransform_ball_radial`, `truncatedIsotropicStructureFactor_eq_fourier`:
  3D spherical-shell Fourier transform of a ball-truncated radial profile and identification with
  `truncatedIsotropicStructureFactor`.
- `truncatedIsotropicStructureFactor_zero`, `exists_truncatedIsotropicStructureFactor_lt_zero`:
  closed-form empty-core spherical-Bessel formula and explicit positivity violation under sharp
  real-space cutoff.

## Source correspondence

- `XPCS_paper.tex`:
  - Section 3.1, lines 470--493 (continuum truncated radial pair-correlation structure factor
    $1 + 4\pi\rho_0\int_0^{r_{\mathrm{cut}}} r^2(g(r) - 1)\,\mathrm{sinc}(qr)\,\mathrm{d}r$ via
    3D spherical-shell Fourier integration and sharp-cutoff negativity).

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2204_13241

/-! ### Continuum Truncated Radial Pair-Correlation Structure Factor -/

/-- Continuum isotropic static structure factor truncated at real-space pair-cutoff radius `r_cut`
for bulk number density `ρ₀` and radial pair-distribution function `g_rad`:
$$S_{< r_{\mathrm{cut}}}(q) = 1 + 4\pi\rho_0 \int_0^{r_{\mathrm{cut}}}
  r^2 \left(g(r) - 1\right) \mathrm{sinc}(q r)\,\mathrm{d}r.$$ -/
noncomputable def truncatedIsotropicStructureFactor
    (ρ₀ r_cut : ℝ) (g_rad : ℝ → ℝ) (q_mag : ℝ) : ℝ :=
  1 + 4 * Real.pi * ρ₀ * ∫ r in (0 : ℝ)..r_cut, r ^ 2 * (g_rad r - 1) * Real.sinc (q_mag * r)

theorem truncatedIsotropicStructureFactor_def
    (ρ₀ r_cut : ℝ) (g_rad : ℝ → ℝ) (q_mag : ℝ) :
    truncatedIsotropicStructureFactor ρ₀ r_cut g_rad q_mag =
      1 + 4 * Real.pi * ρ₀ *
        ∫ r in (0 : ℝ)..r_cut, r ^ 2 * (g_rad r - 1) * Real.sinc (q_mag * r) := by rfl

@[simp]
theorem truncatedIsotropicStructureFactor_zero_cutoff
    (ρ₀ : ℝ) (g_rad : ℝ → ℝ) (q_mag : ℝ) :
    truncatedIsotropicStructureFactor ρ₀ 0 g_rad q_mag = 1 := by
  simp [truncatedIsotropicStructureFactor_def]

@[simp]
theorem truncatedIsotropicStructureFactor_zero_density
    (r_cut : ℝ) (g_rad : ℝ → ℝ) (q_mag : ℝ) :
    truncatedIsotropicStructureFactor 0 r_cut g_rad q_mag = 1 := by
  simp [truncatedIsotropicStructureFactor_def]

@[simp]
theorem truncatedIsotropicStructureFactor_const_one (ρ₀ r_cut q_mag : ℝ) :
    truncatedIsotropicStructureFactor ρ₀ r_cut (fun _ ↦ 1) q_mag = 1 := by
  simp [truncatedIsotropicStructureFactor_def]

/-- For nonzero wavevector magnitude `q_mag ≠ 0`, `truncatedIsotropicStructureFactor` rewrites in
standard `sin (q_mag * r) / (q_mag * r)` form. -/
theorem truncatedIsotropicStructureFactor_eq_sin_div
    (ρ₀ r_cut : ℝ) (g_rad : ℝ → ℝ) {q_mag : ℝ} (hq : q_mag ≠ 0) :
    truncatedIsotropicStructureFactor ρ₀ r_cut g_rad q_mag =
      1 + 4 * Real.pi * ρ₀ *
        ∫ r in (0 : ℝ)..r_cut,
          r ^ 2 * (g_rad r - 1) * (Real.sin (q_mag * r) / (q_mag * r)) := by
  rw [truncatedIsotropicStructureFactor_def]
  congr 2
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hq hr)]

private lemma norm_exp_neg_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (-Complex.I * ↑θ)‖ = 1 := by
  rw [show -Complex.I * ↑θ = ↑(-θ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- **Three-Dimensional Spherical-Shell Fourier Transform of a Ball-Truncated Radial Function**:
for any cutoff `0 ≤ r_cut` and radial profile `H : ℝ → ℝ` integrable on `Metric.ball 0 r_cut` in
`ℝ^3`, the 3D spatial Fourier transform of `(Metric.ball 0 r_cut).indicator (fun x ↦ H ‖x‖)` at `q`
equals $4\pi \int_0^{r_{\mathrm{cut}}} r^2 H(r)\,\mathrm{sinc}(\lvert\bm{q}\rvert r)\,\mathrm{d}r$.
-/
theorem spatialFourierTransform_ball_radial {r_cut : ℝ} (hcut : 0 ≤ r_cut) {H : ℝ → ℝ}
    (hH : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ H ‖x‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r_cut))
    (q : EuclideanSpace ℝ (Fin 3)) :
    spatialFourierTransform
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r_cut).indicator fun x ↦ H ‖x‖) q =
      ((4 * Real.pi * ∫ r in (0 : ℝ)..r_cut, r ^ 2 * H r * Real.sinc (‖q‖ * r) : ℝ) : ℂ) := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r_cut
  let F : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun x ↦ (H ‖x‖ : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x))
  have hind_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ((B.indicator (fun y ↦ H ‖y‖) x : ℝ) : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x))) =
      B.indicator F := by
    ext x; by_cases hx : x ∈ B <;> simp [F, hx]
  have hF_int : IntegrableOn F B := by
    have hasm : AEStronglyMeasurable F (MeasureTheory.volume.restrict B) :=
      (Complex.continuous_ofReal.aestronglyMeasurable.comp_aemeasurable
        hH.aestronglyMeasurable.aemeasurable).mul
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (-Complex.I * ↑(inner ℝ q x))).aestronglyMeasurable
    refine hH.norm.mono' hasm (ae_of_all _ fun x ↦ ?_)
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, norm_exp_neg_I_mul_ofReal, mul_one]
  have harea : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ =
      ENNReal.ofReal (4 * Real.pi) := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have htoSphere : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ENNReal.ofReal (4 * Real.pi) •
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, harea, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      one_smul]
  rw [spatialFourierTransform_def]
  change (∫ x : EuclideanSpace ℝ (Fin 3),
      ((B.indicator (fun y ↦ H ‖y‖) x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q x))) = _
  rw [hind_eq, MeasureTheory.integral_indicator measurableSet_ball,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hF_int]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  rw [hfin]
  have hshell : ∀ r ∈ Set.Ioo (0 : ℝ) r_cut,
      r ^ 2 • (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          F (r • (u : EuclideanSpace ℝ (Fin 3)))
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
        ((4 * Real.pi * (r ^ 2 * H r * Real.sinc (‖q‖ * r)) : ℝ) : ℂ) := by
    intro r hr
    have hF_smul : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          F (r • (u : EuclideanSpace ℝ (Fin 3)))) =
        fun (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ (H r : ℂ) *
          Complex.exp (-Complex.I * ↑(inner ℝ (r • (u : EuclideanSpace ℝ (Fin 3))) q)) := by
      ext u
      dsimp only [F]
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.1.le,
        real_inner_comm]
    rw [hF_smul, htoSphere, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      integral_const_mul, sphericalAverage_exp_neg_I_inner r q, mul_comm r ‖q‖,
      Complex.real_smul, Complex.real_smul]
    push_cast; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hshell,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcut]
  have hpull : (∫ r in (0 : ℝ)..r_cut,
        ((4 * Real.pi * (r ^ 2 * H r * Real.sinc (‖q‖ * r)) : ℝ) : ℂ)) =
      (4 * Real.pi : ℂ) *
        ∫ r in (0 : ℝ)..r_cut, ((r ^ 2 * H r * Real.sinc (‖q‖ * r) : ℝ) : ℂ) := by
    have hfun : (fun r : ℝ ↦ ((4 * Real.pi * (r ^ 2 * H r * Real.sinc (‖q‖ * r)) : ℝ) : ℂ)) =
        fun r ↦ (4 * Real.pi : ℂ) * ((r ^ 2 * H r * Real.sinc (‖q‖ * r) : ℝ) : ℂ) := by
      ext r; push_cast; rfl
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hpull, intervalIntegral.integral_ofReal]
  push_cast; rfl

/-- **Continuum Truncated Structure Factor as 3D Ball-Cutoff Fourier Transform**: for any
`0 ≤ r_cut` and radial pair-correlation function `g_rad` with `x ↦ g_rad ‖x‖ - 1` integrable on
`Metric.ball 0 r_cut`, `truncatedIsotropicStructureFactor ρ₀ r_cut g_rad ‖q‖` equals `1` plus the
real part of the 3D spatial Fourier transform of `ρ₀ * (g_rad ‖x‖ - 1)` truncated to
`Metric.ball 0 r_cut`. -/
theorem truncatedIsotropicStructureFactor_eq_fourier (ρ₀ : ℝ) {r_cut : ℝ} (hcut : 0 ≤ r_cut)
    {g_rad : ℝ → ℝ}
    (hg : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ g_rad ‖x‖ - 1)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r_cut))
    (q : EuclideanSpace ℝ (Fin 3)) :
    truncatedIsotropicStructureFactor ρ₀ r_cut g_rad ‖q‖ =
      1 + (spatialFourierTransform
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r_cut).indicator
          fun x ↦ ρ₀ * (g_rad ‖x‖ - 1)) q).re := by
  have hfour :=
    spatialFourierTransform_ball_radial (H := fun r ↦ ρ₀ * (g_rad r - 1)) hcut (hg.const_mul ρ₀) q
  rw [hfour, Complex.ofReal_re, truncatedIsotropicStructureFactor_def]
  have hpull : (∫ r in (0 : ℝ)..r_cut, r ^ 2 * (ρ₀ * (g_rad r - 1)) * Real.sinc (‖q‖ * r)) =
      ρ₀ * ∫ r in (0 : ℝ)..r_cut, r ^ 2 * (g_rad r - 1) * Real.sinc (‖q‖ * r) := by
    have hfun : (fun r : ℝ ↦ r ^ 2 * (ρ₀ * (g_rad r - 1)) * Real.sinc (‖q‖ * r)) =
        fun r ↦ ρ₀ * (r ^ 2 * (g_rad r - 1) * Real.sinc (‖q‖ * r)) := by
      ext r; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hpull]; ring

/-- **Closed-Form Excluded-Volume / Empty-Core Cutoff Structure Factor**: for `g_rad = 0` inside
`r_cut` and `q_mag ≠ 0`, `truncatedIsotropicStructureFactor` evaluates in closed spherical-Bessel
form
$1 - 4\pi\rho_0 (\sin(q r_{\mathrm{cut}}) - q r_{\mathrm{cut}} \cos(q r_{\mathrm{cut}})) / q^3$.
-/
theorem truncatedIsotropicStructureFactor_zero
    (ρ₀ r_cut : ℝ) {q_mag : ℝ} (hq : q_mag ≠ 0) :
    truncatedIsotropicStructureFactor ρ₀ r_cut (fun _ ↦ 0) q_mag =
      1 - 4 * Real.pi * ρ₀ *
        (Real.sin (q_mag * r_cut) - q_mag * r_cut * Real.cos (q_mag * r_cut)) / q_mag ^ 3 := by
  rw [truncatedIsotropicStructureFactor_eq_sin_div ρ₀ r_cut (fun _ ↦ 0) hq]
  have hfun : (fun r : ℝ ↦ r ^ 2 * ((0 : ℝ) - 1) * (Real.sin (q_mag * r) / (q_mag * r))) =
      fun r ↦ -(r * Real.sin (q_mag * r) / q_mag) := by
    ext r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp [hq, hr]; ring
  rw [hfun]
  let F : ℝ → ℝ :=
    fun r ↦ -(Real.sin (q_mag * r) - q_mag * r * Real.cos (q_mag * r)) / q_mag ^ 3
  have hderiv : ∀ r : ℝ, HasDerivAt F (-(r * Real.sin (q_mag * r) / q_mag)) r := fun r ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ q_mag * t) (q_mag * 1) r :=
      (hasDerivAt_id r).const_mul q_mag
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (q_mag * t))
        (Real.cos (q_mag * r) * (q_mag * 1)) r := hlin.sin
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (q_mag * t))
        (-Real.sin (q_mag * r) * (q_mag * 1)) r := hlin.cos
    have hmul : HasDerivAt (fun t : ℝ ↦ (q_mag * t) * Real.cos (q_mag * t))
        ((q_mag * 1) * Real.cos (q_mag * r) +
          (q_mag * r) * (-Real.sin (q_mag * r) * (q_mag * 1))) r := hlin.mul hcos
    refine ((hsin.sub hmul).neg.div_const (q_mag ^ 3)).congr_deriv ?_
    field_simp [hq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
    ((by fun_prop : Continuous fun r : ℝ ↦
      -(r * Real.sin (q_mag * r) / q_mag)).intervalIntegrable _ _)]
  dsimp only [F]
  simp only [mul_zero, Real.sin_zero, zero_mul, sub_zero, neg_zero, zero_div]
  ring

/-- **Unphysical Negativity of Continuum Sharp Pair-Cutoff Structure Factor**: there exist positive
bulk density `ρ₀ > 0`, cutoff radius `r_cut > 0`, and wavevector magnitude `q_mag > 0` for which
truncating `g_rad - 1` sharply at `r_cut` yields a strictly negative structure factor. -/
theorem exists_truncatedIsotropicStructureFactor_lt_zero :
    ∃ ρ₀ r_cut q_mag : ℝ,
      0 < ρ₀ ∧ 0 < r_cut ∧ 0 < q_mag ∧
        truncatedIsotropicStructureFactor ρ₀ r_cut (fun _ ↦ 0) q_mag < 0 := by
  refine ⟨Real.pi, 1, Real.pi, Real.pi_pos, zero_lt_one, Real.pi_pos, ?_⟩
  rw [truncatedIsotropicStructureFactor_zero Real.pi 1 Real.pi_ne_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [mul_one, Real.sin_pi, Real.cos_pi]
  have hval : 1 - 4 * Real.pi * Real.pi * (0 - Real.pi * -1) / Real.pi ^ 3 = -3 := by
    field_simp [hpi]; ring
  linarith

end Papers.arxiv_2204_13241

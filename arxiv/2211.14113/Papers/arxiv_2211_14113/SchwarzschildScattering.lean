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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2211_14113.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2211_14113.AsymptoticRegimes

/-!
# Classical Scalar Wave Scattering on a Schwarzschild Background

Formalization of Section 5 of Pijnenburg, Cusin, Pitrou, and Uzan, *Rutherford
scattering of quantum and classical fields* (`arXiv:2211.14113v1`), proved under standard Lean
axioms: Schwarzschild metric lapse and tortoise coordinate bijection, reduction of the curved
d'Alembertian for monochromatic spherical modes to the Regge–Wheeler equation, Liouville rescaling
and its $O(r^{-3})$ large-radius expansion, long-wavelength dominance and reduction to the
dimensionless Coulomb wave equation with $\gamma = -2 M \omega$ and $\rho = \omega r$, and the
large-$r$ $O(r^{-2})$ partial-wave asymptotic decomposition.

## Main declarations
- `schwarzschildLapse_pos`, `schwarzschildLapse_lt_one`, `hasDerivAt_schwarzschildLapse`,
  `hasDerivAt_deriv_schwarzschildLapse`
- `hasDerivAt_tortoiseCoord`, `strictMonoOn_tortoiseCoord`, `tendsto_tortoiseCoord_nhdsGT`,
  `tendsto_tortoiseCoord_atTop`, `bijOn_tortoiseCoord`
- `schwarzschildScalarMode`, `schwarzschildWaveOp`, `schwarzschildWaveOp_mode_eq`,
  `schwarzschildWaveOp_mode_eq_zero_iff`, `reggeWheeler_tortoise_eq`,
  `reggeWheeler_tortoise_iff`, `schwarzschildWaveOp_mode_eq_zero_iff_tortoise`
- `schwarzschildExactPotential`, `reggeWheeler_liouville_eq`, `reggeWheeler_liouville_iff`,
  `isBigO_schwarzschildExactPotential_sub_expansion`, `one_le_of_longWavelength_dominance`,
  `longWavelength_centrifugal_dominance`
- `longWavelengthODE_rescale_iff`, `schwarzschildPhaseShift`,
  `exp_two_mul_I_schwarzschildPhaseShift`,
  `coulombRadialCoord_div_eq_schwarzschildCoulombCoord`,
  `mul_schwarzschildCoulombCoord_eq_coulombRadialCoord`, `schwarzschildLongWavelengthUbar`,
  `schwarzschildLongWavelengthU`, `schwarzschildLongWavelengthUbar_ode`,
  `isBigO_schwarzschildLongWavelengthUbar_div_sub_asymptotic`,
  `isBigO_schwarzschildLongWavelengthU_div_sub_asymptotic`

## Source correspondence
- `DraftRutherford.tex` (`arXiv:2211.14113v1`):
  Section 5 (, lines 727–791), including equations (736)–(785).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2211_14113

open Asymptotics Complex Filter Real Set
open scoped Real Topology

/-! ### 1. Schwarzschild Metric Lapse and Tortoise Coordinate -/

/-- Outside the Schwarzschild horizon ($r > r_s$ with $r > 0$), the lapse function
$A(r) = 1 - r_s / r$ is strictly positive. -/
theorem schwarzschildLapse_pos {rs r : ℝ} (hr0 : 0 < r) (hr : rs < r) :
    0 < schwarzschildLapse rs r := by
  rw [schwarzschildLapse_def, sub_pos, div_lt_one hr0]
  exact hr

/-- For positive Schwarzschild radius $r_s > 0$ and $r > 0$, the lapse function satisfies
$A(r) < 1$. -/
theorem schwarzschildLapse_lt_one {rs r : ℝ} (hrs : 0 < rs) (hr : 0 < r) :
    schwarzschildLapse rs r < 1 := by
  rw [schwarzschildLapse_def, sub_lt_self_iff]
  exact div_pos hrs hr

/-- First derivative $A'(r) = r_s / r^2$ of the Schwarzschild lapse function for $r \neq 0$. -/
theorem hasDerivAt_schwarzschildLapse (rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwarzschildLapse rs) (rs / r ^ 2) r := by
  rw [show schwarzschildLapse rs = fun s : ℝ ↦ 1 - rs / s from
    funext (schwarzschildLapse_def rs)]
  have h1 : HasDerivAt (fun s : ℝ ↦ rs / s) (-rs / r ^ 2) r := by
    simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id r).inv hr).const_mul rs
  exact (h1.const_sub 1).congr_deriv (by ring)

/-- Second derivative $A''(r) = -2 r_s / r^3$ of the Schwarzschild lapse function for
$r \neq 0$. -/
theorem hasDerivAt_deriv_schwarzschildLapse (rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (schwarzschildLapse rs)) (-2 * rs / r ^ 3) r := by
  have hev : deriv (schwarzschildLapse rs) =ᶠ[𝓝 r] fun s : ℝ ↦ rs / s ^ 2 := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact (hasDerivAt_schwarzschildLapse rs hs).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h2 : HasDerivAt (fun s : ℝ ↦ rs * (s ^ 2)⁻¹)
      (rs * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r :=
    ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul rs
  refine (h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
  norm_num; field_simp [hr]

/-- Derivative of the Schwarzschild tortoise coordinate:
$\frac{\mathrm{d} r_*}{\mathrm{d} r} = \frac{1}{A(r)}$ for $r > r_s > 0$. -/
theorem hasDerivAt_tortoiseCoord {rs r : ℝ} (hrs : 0 < rs) (hr : rs < r) :
    HasDerivAt (tortoiseCoord rs) (1 / schwarzschildLapse rs r) r := by
  rw [show tortoiseCoord rs = fun s : ℝ ↦ s + rs * Real.log (s / rs - 1) from
    funext (tortoiseCoord_def rs)]
  have hsub_pos : 0 < r / rs - 1 := sub_pos.mpr ((one_lt_div hrs).mpr hr)
  have hlin : HasDerivAt (fun s : ℝ ↦ s / rs - 1) (1 / rs) r := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id r).div_const rs).sub_const 1
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / rs - 1)) ((1 / rs) / (r / rs - 1)) r :=
    hlin.log hsub_pos.ne'
  refine ((hasDerivAt_id r).add (hlog.const_mul rs)).congr_deriv ?_
  rw [schwarzschildLapse_def]
  have hr0 : r ≠ 0 := (hrs.trans hr).ne'
  have hrs_ne : rs ≠ 0 := hrs.ne'
  have hrm : r - rs ≠ 0 := (sub_pos.mpr hr).ne'
  field_simp [hr0, hrs_ne, hsub_pos.ne', hrm]; ring

/-- The tortoise coordinate $r_*(r)$ is strictly increasing on $(r_s, \infty)$ for $r_s > 0$. -/
theorem strictMonoOn_tortoiseCoord {rs : ℝ} (hrs : 0 < rs) :
    StrictMonoOn (tortoiseCoord rs) (Set.Ioi rs) := by
  intro x hx y hy hxy
  rw [tortoiseCoord_def, tortoiseCoord_def]
  have hx' : 0 < x / rs - 1 := sub_pos.mpr ((one_lt_div hrs).mpr hx)
  have hlt : x / rs - 1 < y / rs - 1 := sub_lt_sub_right (div_lt_div_of_pos_right hxy hrs) 1
  exact add_lt_add hxy (mul_lt_mul_of_pos_left (Real.log_lt_log hx' hlt) hrs)

/-- Near the horizon $r \to r_s^+$, the tortoise coordinate diverges to $-\infty$. -/
theorem tendsto_tortoiseCoord_nhdsGT {rs : ℝ} (hrs : 0 < rs) :
    Tendsto (tortoiseCoord rs) (𝓝[>] rs) atBot := by
  rw [show tortoiseCoord rs = fun r : ℝ ↦ r + rs * Real.log (r / rs - 1) from
    funext (tortoiseCoord_def rs)]
  have hinner : Tendsto (fun r : ℝ ↦ r / rs - 1) (𝓝[>] rs) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto (fun r : ℝ ↦ r / rs - 1) (𝓝 rs) (𝓝 (rs / rs - 1)) :=
        ((continuous_id.div_const rs).sub continuous_const).continuousAt
      rw [div_self hrs.ne', sub_self] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : rs < r)
      exact sub_pos.mpr ((one_lt_div hrs).mpr hr)
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (r / rs - 1)) (𝓝[>] rs) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hinner
  have hmul : Tendsto (fun r : ℝ ↦ rs * Real.log (r / rs - 1)) (𝓝[>] rs) atBot :=
    Filter.Tendsto.const_mul_atBot hrs hlog
  exact (tendsto_id.mono_left nhdsWithin_le_nhds).add_atBot hmul

/-- At spatial infinity $r \to +\infty$, the tortoise coordinate diverges to $+\infty$. -/
theorem tendsto_tortoiseCoord_atTop {rs : ℝ} (hrs : 0 < rs) :
    Tendsto (tortoiseCoord rs) atTop atTop := by
  rw [show tortoiseCoord rs = fun r : ℝ ↦ r + rs * Real.log (r / rs - 1) from
    funext (tortoiseCoord_def rs)]
  have hlin : Tendsto (fun r : ℝ ↦ r / rs - 1) atTop atTop := by
    have hdiv : Tendsto (fun r : ℝ ↦ rs⁻¹ * r) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (inv_pos.mpr hrs) tendsto_id
    simpa [div_eq_inv_mul, sub_eq_add_neg] using hdiv.atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun r : ℝ ↦ rs * Real.log (r / rs - 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hrs (Real.tendsto_log_atTop.comp hlin)
  exact tendsto_id.atTop_add_atTop hlog

/-- For $r_s > 0$, the tortoise coordinate defines a bijection from $(r_s, \infty)$ onto
$\mathbb{R}$. -/
theorem bijOn_tortoiseCoord {rs : ℝ} (hrs : 0 < rs) :
    Set.BijOn (tortoiseCoord rs) (Set.Ioi rs) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, (strictMonoOn_tortoiseCoord hrs).injOn, fun y _ ↦ ?_⟩
  have hbot : ∀ᶠ r in 𝓝[>] rs, tortoiseCoord rs r < y :=
    (tendsto_tortoiseCoord_nhdsGT hrs).eventually (eventually_lt_atBot y)
  have htop : ∀ᶠ r in atTop, y < tortoiseCoord rs r :=
    (tendsto_tortoiseCoord_atTop hrs).eventually (eventually_gt_atTop y)
  have : (𝓝[>] rs).NeBot := nhdsGT_neBot rs
  obtain ⟨a, ha_gt, ha_lt⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi rs)) hbot).exists
  obtain ⟨b, hb_gt, hb_lt⟩ := (Filter.Eventually.and (Ioi_mem_atTop a) htop).exists
  have hcont : ContinuousOn (tortoiseCoord rs) (Set.Icc a b) := fun r hr ↦
    (hasDerivAt_tortoiseCoord hrs (lt_of_lt_of_le ha_gt hr.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc (le_of_lt hb_gt) hcont
    ⟨le_of_lt ha_lt, le_of_lt hb_lt⟩
  exact ⟨c, lt_of_lt_of_le ha_gt hc_mem.1, hc_eq⟩

/-! ### 2. Curved-Background Scalar Wave Reduction and Regge–Wheeler ODE -/

/-- Monochromatic radial scalar mode $\Phi_\ell(t, r) = e^{-i\omega t} u(r) / r$. -/
noncomputable def schwarzschildScalarMode (ω : ℝ) (u : ℝ → ℂ) (t r : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) * u r / (r : ℂ)

/-- Defining formula for `schwarzschildScalarMode`. -/
lemma schwarzschildScalarMode_def (ω : ℝ) (u : ℝ → ℂ) (t r : ℝ) :
    schwarzschildScalarMode ω u t r =
      Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) * u r / (r : ℂ) := by rfl

/-- Radial-temporal Schwarzschild d'Alembertian operator acting on the $\ell$-th spherical mode
$\Phi_\ell(t, r)$:
$-A(r)^{-1} \partial_t^2 \Phi_\ell + r^{-2} \partial_r(r^2 A(r) \partial_r \Phi_\ell)
- \frac{\ell(\ell+1)}{r^2} \Phi_\ell$. -/
noncomputable def schwarzschildWaveOp (rs : ℝ) (ℓ : ℕ) (Φ : ℝ → ℝ → ℂ) (t r : ℝ) : ℂ :=
  -((1 / schwarzschildLapse rs r : ℝ) : ℂ) * deriv (deriv (fun t' ↦ Φ t' r)) t +
    ((1 / r ^ 2 : ℝ) : ℂ) *
      deriv (fun r' ↦ ((r' ^ 2 * schwarzschildLapse rs r' : ℝ) : ℂ) *
        deriv (fun s ↦ Φ t s) r') r -
    (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * Φ t r

/-- Defining formula for `schwarzschildWaveOp`. -/
lemma schwarzschildWaveOp_def (rs : ℝ) (ℓ : ℕ) (Φ : ℝ → ℝ → ℂ) (t r : ℝ) :
    schwarzschildWaveOp rs ℓ Φ t r =
      -((1 / schwarzschildLapse rs r : ℝ) : ℂ) * deriv (deriv (fun t' ↦ Φ t' r)) t +
        ((1 / r ^ 2 : ℝ) : ℂ) *
          deriv (fun r' ↦ ((r' ^ 2 * schwarzschildLapse rs r' : ℝ) : ℂ) *
            deriv (fun s ↦ Φ t s) r') r -
        (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * Φ t r := by rfl

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x :=
  ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.comp x
    (hf.fderiv_right (by norm_num))).differentiableAt one_ne_zero

private lemma hasDerivAt_ofReal_schwarzschildLapse (rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (schwarzschildLapse rs s : ℂ)) ((rs / r ^ 2 : ℝ) : ℂ) r :=
  (hasDerivAt_schwarzschildLapse rs hr).ofReal_comp

private lemma hasDerivAt_exp_neg_I_mul_omega (ω t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ Complex.exp (-Complex.I * ((ω * t' : ℝ) : ℂ)))
      (-Complex.I * (ω : ℂ) * Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ))) t := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ -Complex.I * ((ω * t' : ℝ) : ℂ))
      (-Complex.I * (ω : ℂ)) t := by
    have hmul : HasDerivAt (fun t' : ℝ ↦ (ω * t' : ℝ)) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    simpa using hmul.ofReal_comp.const_mul (-Complex.I)
  simpa [mul_comm] using h1.cexp

/-- Exact algebraic factorization of the Schwarzschild d'Alembertian mode operator on a
monochromatic radial mode $\Phi_\ell(t, r) = e^{-i\omega t} u(r) / r$ in terms of the
Regge–Wheeler differential operator. -/
theorem schwarzschildWaveOp_mode_eq {rs ω t r : ℝ} (ℓ : ℕ) (hrs : 0 < rs) (hr : rs < r)
    {u : ℝ → ℂ} (hu : ContDiffAt ℝ 2 u r) :
    schwarzschildWaveOp rs ℓ (schwarzschildScalarMode ω u) t r =
      (Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) /
        ((r * schwarzschildLapse rs r : ℝ) : ℂ)) *
      (((schwarzschildLapse rs r : ℂ) *
          deriv (fun r' ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r') r) +
        ((ω ^ 2 - reggeWheelerVeff rs ℓ r : ℝ) : ℂ) * u r) := by
  have hr0 : 0 < r := hrs.trans hr
  have hr_ne : r ≠ 0 := hr0.ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hA_pos : 0 < schwarzschildLapse rs r := schwarzschildLapse_pos hr0 hr
  have hAC : (schwarzschildLapse rs r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  let E : ℂ := Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ))
  have hd_t : ∀ t' : ℝ,
      deriv (fun s ↦ schwarzschildScalarMode ω u s r) t' =
        -Complex.I * (ω : ℂ) * schwarzschildScalarMode ω u t' r := fun t' ↦ by
    have h := ((hasDerivAt_exp_neg_I_mul_omega ω t').mul_const (u r)).div_const (r : ℂ)
    rw [show (fun s : ℝ ↦ schwarzschildScalarMode ω u s r) =
      fun s : ℝ ↦ Complex.exp (-Complex.I * ((ω * s : ℝ) : ℂ)) * u r / (r : ℂ) from
        funext fun s ↦ schwarzschildScalarMode_def ω u s r, h.deriv, schwarzschildScalarMode_def]
    ring
  have hd2_t : deriv (deriv (fun s ↦ schwarzschildScalarMode ω u s r)) t =
      -(((ω ^ 2 : ℝ) : ℂ)) * schwarzschildScalarMode ω u t r := by
    rw [funext hd_t]
    have h := ((hasDerivAt_exp_neg_I_mul_omega ω t).mul_const (u r)).div_const (r : ℂ)
    have h2 := h.const_mul (-Complex.I * (ω : ℂ))
    rw [show (fun s : ℝ ↦ -Complex.I * (ω : ℂ) * schwarzschildScalarMode ω u s r) =
      fun s : ℝ ↦ -Complex.I * (ω : ℂ) *
        (Complex.exp (-Complex.I * ((ω * s : ℝ) : ℂ)) * u r / (r : ℂ)) from
        funext fun s ↦ by rw [schwarzschildScalarMode_def], h2.deriv, schwarzschildScalarMode_def]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hd_r_ev : ∀ᶠ r' in 𝓝 r,
      ((r' ^ 2 * schwarzschildLapse rs r' : ℝ) : ℂ) *
        deriv (fun s ↦ schwarzschildScalarMode ω u t s) r' =
      E * ((r' : ℂ) * ((schwarzschildLapse rs r' : ℂ) * deriv u r') -
        (schwarzschildLapse rs r' : ℂ) * u r') := by
    filter_upwards [eventually_ne_nhds hr_ne, hu.eventually (by simp)] with r' hr' hu'
    have hr'C : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'
    have hdu' : HasDerivAt u (deriv u r') r' := (hu'.differentiableAt (by norm_num)).hasDerivAt
    have hmode : HasDerivAt (fun s ↦ schwarzschildScalarMode ω u t s)
        ((E * deriv u r' * (r' : ℂ) - E * u r' * 1) / (r' : ℂ) ^ 2) r' := by
      rw [show (fun s : ℝ ↦ schwarzschildScalarMode ω u t s) =
        fun s : ℝ ↦ (E * u s) / (s : ℂ) from funext fun s ↦ schwarzschildScalarMode_def ω u t s]
      exact (hdu'.const_mul E).div (hasDerivAt_id r').ofReal_comp hr'C
    rw [hmode.deriv]; push_cast; field_simp [hr'C]
  have hdA : HasDerivAt (fun r' : ℝ ↦ (schwarzschildLapse rs r' : ℂ)) ((rs / r ^ 2 : ℝ) : ℂ) r :=
    hasDerivAt_ofReal_schwarzschildLapse rs hr_ne
  have hdu : HasDerivAt u (deriv u r) r := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hd_Au : HasDerivAt (fun r' : ℝ ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r')
      (deriv (fun r' ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r') r) r :=
    (hdA.differentiableAt.mul (differentiableAt_deriv_of_contDiffAt hu)).hasDerivAt
  have hd_inner : HasDerivAt
      (fun r' : ℝ ↦ E * ((r' : ℂ) * ((schwarzschildLapse rs r' : ℂ) * deriv u r') -
        (schwarzschildLapse rs r' : ℂ) * u r'))
      (E * ((r : ℂ) * deriv (fun r' ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r') r -
        ((rs / r ^ 2 : ℝ) : ℂ) * u r)) r :=
    ((((hasDerivAt_id r).ofReal_comp.mul hd_Au).sub (hdA.mul hdu)).const_mul E).congr_deriv (by
      simp only [id_eq, Complex.ofReal_one]; ring)
  rw [schwarzschildWaveOp_def, hd2_t, Filter.EventuallyEq.deriv_eq hd_r_ev, hd_inner.deriv,
    schwarzschildScalarMode_def, reggeWheelerVeff_def]
  change -((1 / schwarzschildLapse rs r : ℝ) : ℂ) * (-(((ω ^ 2 : ℝ) : ℂ)) * (E * u r / (r : ℂ))) +
      ((1 / r ^ 2 : ℝ) : ℂ) *
        (E * ((r : ℂ) * deriv (fun r' ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r') r -
          ((rs / r ^ 2 : ℝ) : ℂ) * u r)) -
      (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * (E * u r / (r : ℂ)) =
    (E / ((r * schwarzschildLapse rs r : ℝ) : ℂ)) *
      (((schwarzschildLapse rs r : ℂ) *
          deriv (fun r' ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r') r) +
        ((ω ^ 2 - (1 / r ^ 2) * schwarzschildLapse rs r *
          (rs / r + (ℓ : ℝ) * ((ℓ : ℝ) + 1)) : ℝ) : ℂ) * u r)
  push_cast
  set A : ℂ := (schwarzschildLapse rs r : ℂ)
  set D : ℂ := deriv (fun r' ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r') r
  field_simp [hrC, hAC]; ring

/-- Equivalence between the Schwarzschild scalar wave equation for a monochromatic spherical mode
$\Phi_\ell(t, r) = e^{-i\omega t} u(r) / r$ and the radial Regge–Wheeler equation for $u(r)$
outside the horizon ($r > r_s > 0$). -/
theorem schwarzschildWaveOp_mode_eq_zero_iff {rs ω t r : ℝ} (ℓ : ℕ) (hrs : 0 < rs) (hr : rs < r)
    {u : ℝ → ℂ} (hu : ContDiffAt ℝ 2 u r) :
    schwarzschildWaveOp rs ℓ (schwarzschildScalarMode ω u) t r = 0 ↔
      ((schwarzschildLapse rs r : ℂ) *
          deriv (fun r' ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r') r) +
        ((ω ^ 2 - reggeWheelerVeff rs ℓ r : ℝ) : ℂ) * u r = 0 := by
  rw [schwarzschildWaveOp_mode_eq ℓ hrs hr hu, mul_eq_zero, or_iff_right]
  have hr0 : 0 < r := hrs.trans hr
  have hden : ((r * schwarzschildLapse rs r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hr0 (schwarzschildLapse_pos hr0 hr)).ne'
  exact div_ne_zero (Complex.exp_ne_zero _) hden

/-- Exact chain-rule identity equating the tortoise-coordinate Regge–Wheeler operator acting on
$U(r_*)$ with the radial Regge–Wheeler operator acting on $u(r) = U(r_*(r))$ for $r > r_s > 0$. -/
theorem reggeWheeler_tortoise_eq {rs ω r : ℝ} (ℓ : ℕ) (hrs : 0 < rs) (hr : rs < r)
    {U u : ℝ → ℂ} (hU : ContDiffAt ℝ 2 U (tortoiseCoord rs r))
    (hu : ∀ r' : ℝ, rs < r' → u r' = U (tortoiseCoord rs r')) :
    deriv (deriv U) (tortoiseCoord rs r) +
        ((ω ^ 2 - reggeWheelerVeff rs ℓ r : ℝ) : ℂ) * U (tortoiseCoord rs r) =
      ((schwarzschildLapse rs r : ℂ) *
          deriv (fun r' ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r') r) +
        ((ω ^ 2 - reggeWheelerVeff rs ℓ r : ℝ) : ℂ) * u r := by
  have hcont_t : ContinuousAt (tortoiseCoord rs) r :=
    (hasDerivAt_tortoiseCoord hrs hr).continuousAt
  have hA_ne : (schwarzschildLapse rs r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (schwarzschildLapse_pos (hrs.trans hr) hr).ne'
  have hAu_ev : (fun r' : ℝ ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r') =ᶠ[𝓝 r]
      fun r' : ℝ ↦ deriv U (tortoiseCoord rs r') := by
    have hU_ev : ∀ᶠ y in 𝓝 (tortoiseCoord rs r), ContDiffAt ℝ 2 U y := hU.eventually (by simp)
    filter_upwards [Ioi_mem_nhds hr, hcont_t.eventually hU_ev] with r' hr' hU'
    have hu_loc : u =ᶠ[𝓝 r'] fun s ↦ U (tortoiseCoord rs s) := by
      filter_upwards [Ioi_mem_nhds hr'] with s hs using hu s hs
    have hcomp : HasDerivAt (fun s ↦ U (tortoiseCoord rs s))
        ((1 / schwarzschildLapse rs r' : ℝ) • deriv U (tortoiseCoord rs r')) r' :=
      ((hU'.differentiableAt (by norm_num)).hasDerivAt).scomp r'
        (hasDerivAt_tortoiseCoord hrs hr')
    rw [hu_loc.deriv_eq, hcomp.deriv, Complex.real_smul]
    have hA' : (schwarzschildLapse rs r' : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (schwarzschildLapse_pos (hrs.trans hr') hr').ne'
    push_cast; field_simp [hA']
  have hd2_comp : HasDerivAt (fun r' ↦ deriv U (tortoiseCoord rs r'))
      ((1 / schwarzschildLapse rs r : ℝ) • deriv (deriv U) (tortoiseCoord rs r)) r :=
    (differentiableAt_deriv_of_contDiffAt hU).hasDerivAt.scomp r (hasDerivAt_tortoiseCoord hrs hr)
  rw [Filter.EventuallyEq.deriv_eq hAu_ev, hd2_comp.deriv, Complex.real_smul, hu r hr]
  push_cast; field_simp [hA_ne]

/-- Equivalence between the tortoise-coordinate Regge–Wheeler equation for $U(r_*)$ and the
radial Regge–Wheeler equation for $u(r) = U(r_*(r))$ outside the horizon ($r > r_s > 0$). -/
theorem reggeWheeler_tortoise_iff {rs ω r : ℝ} (ℓ : ℕ) (hrs : 0 < rs) (hr : rs < r)
    {U u : ℝ → ℂ} (hU : ContDiffAt ℝ 2 U (tortoiseCoord rs r))
    (hu : ∀ r' : ℝ, rs < r' → u r' = U (tortoiseCoord rs r')) :
    deriv (deriv U) (tortoiseCoord rs r) +
        ((ω ^ 2 - reggeWheelerVeff rs ℓ r : ℝ) : ℂ) * U (tortoiseCoord rs r) = 0 ↔
      ((schwarzschildLapse rs r : ℂ) *
          deriv (fun r' ↦ (schwarzschildLapse rs r' : ℂ) * deriv u r') r) +
        ((ω ^ 2 - reggeWheelerVeff rs ℓ r : ℝ) : ℂ) * u r = 0 := by
  rw [reggeWheeler_tortoise_eq ℓ hrs hr hU hu]

/-- Direct equivalence between the Schwarzschild d'Alembertian mode equation for
$\Phi_\ell(t, r) = e^{-i\omega t} u(r) / r$ and the tortoise-coordinate Regge–Wheeler equation
$\frac{\mathrm{d}^2 U}{\mathrm{d} r_*^2} + (\omega^2 - V_{\mathrm{eff}}(r)) U = 0$ where
$u(r) = U(r_*(r))$. -/
theorem schwarzschildWaveOp_mode_eq_zero_iff_tortoise {rs ω t r : ℝ} (ℓ : ℕ) (hrs : 0 < rs)
    (hr : rs < r) {U u : ℝ → ℂ} (hU : ContDiffAt ℝ 2 U (tortoiseCoord rs r))
    (hu : ∀ r' : ℝ, rs < r' → u r' = U (tortoiseCoord rs r')) :
    schwarzschildWaveOp rs ℓ (schwarzschildScalarMode ω u) t r = 0 ↔
      deriv (deriv U) (tortoiseCoord rs r) +
        ((ω ^ 2 - reggeWheelerVeff rs ℓ r : ℝ) : ℂ) * U (tortoiseCoord rs r) = 0 := by
  have ht_cd : ContDiffAt ℝ 2 (tortoiseCoord rs) r := by
    have hev : tortoiseCoord rs =ᶠ[𝓝 r] fun s : ℝ ↦ s + rs * Real.log (s / rs - 1) :=
      Filter.Eventually.of_forall (tortoiseCoord_def rs)
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hsub_ne : r / rs - 1 ≠ 0 := (sub_pos.mpr ((one_lt_div hrs).mpr hr)).ne'
    exact contDiffAt_id.add
      (contDiffAt_const.mul ((contDiffAt_id.div_const rs).sub contDiffAt_const |>.log hsub_ne))
  have hu_cd : ContDiffAt ℝ 2 u r :=
    (hU.comp r ht_cd).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with r' hr' using hu r' hr')
  rw [schwarzschildWaveOp_mode_eq_zero_iff ℓ hrs hr hu_cd, reggeWheeler_tortoise_iff ℓ hrs hr hU hu]

/-! ### 3. Liouville Rescaling and Large-Radius `1 / r` Expansion -/

/-- Exact effective potential for the Liouville-rescaled radial amplitude
$\bar{u}(r) = (1 - 2M/r)^{1/2} u(r)$:
$Q(r) = \frac{\omega^2}{(1 - 2M/r)^2} - \frac{\ell(\ell+1)}{r^2(1 - 2M/r)}
+ \frac{M^2}{r^4(1 - 2M/r)^2}$. -/
noncomputable def schwarzschildExactPotential (M ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  ω ^ 2 / (1 - 2 * M / r) ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (r ^ 2 * (1 - 2 * M / r)) +
    M ^ 2 / (r ^ 4 * (1 - 2 * M / r) ^ 2)

/-- Defining formula for `schwarzschildExactPotential`. -/
lemma schwarzschildExactPotential_def (M ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    schwarzschildExactPotential M ω ℓ r =
      ω ^ 2 / (1 - 2 * M / r) ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (r ^ 2 * (1 - 2 * M / r)) +
        M ^ 2 / (r ^ 4 * (1 - 2 * M / r) ^ 2) := by rfl

private lemma hasDerivAt_sqrt_schwarzschildLapse {rs r : ℝ} (hr0 : 0 < r) (hr : rs < r) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (schwarzschildLapse rs s))
      ((rs / r ^ 2) / (2 * Real.sqrt (schwarzschildLapse rs r))) r := by
  have hA : 0 < schwarzschildLapse rs r := schwarzschildLapse_pos hr0 hr
  exact ((Real.hasDerivAt_sqrt hA.ne').comp r
    (hasDerivAt_schwarzschildLapse rs hr0.ne')).congr_deriv (by ring)

/-- Exact Liouville transformation identity relating the radial Regge–Wheeler operator on
$u(r) = \bar{u}(r) / (1 - 2M/r)^{1/2}$ to the canonical Schrödinger-form ODE for $\bar{u}(r)$
with zero first-derivative term and potential `schwarzschildExactPotential M ω ℓ r`. -/
theorem reggeWheeler_liouville_eq {M ω r : ℝ} (ℓ : ℕ) (hM : 0 < M) (hr : 2 * M < r)
    {u ubar : ℝ → ℂ} (hubar : ContDiffAt ℝ 2 ubar r)
    (hu : ∀ r' : ℝ, 2 * M < r' →
      u r' = ubar r' / ((Real.sqrt (schwarzschildLapse (2 * M) r') : ℝ) : ℂ)) :
    ((schwarzschildLapse (2 * M) r : ℂ) *
        deriv (fun r' ↦ (schwarzschildLapse (2 * M) r' : ℂ) * deriv u r') r) +
      ((ω ^ 2 - reggeWheelerVeff (2 * M) ℓ r : ℝ) : ℂ) * u r =
    ((schwarzschildLapse (2 * M) r * Real.sqrt (schwarzschildLapse (2 * M) r) : ℝ) : ℂ) *
      (deriv (deriv ubar) r + ((schwarzschildExactPotential M ω ℓ r : ℝ) : ℂ) * ubar r) := by
  have hrs : 0 < 2 * M := by positivity
  have hr0 : 0 < r := hrs.trans hr
  have hA_pos : 0 < schwarzschildLapse (2 * M) r := schwarzschildLapse_pos hr0 hr
  have hsq_pos : 0 < Real.sqrt (schwarzschildLapse (2 * M) r) := Real.sqrt_pos.mpr hA_pos
  have hAu_ev : (fun r' : ℝ ↦ (schwarzschildLapse (2 * M) r' : ℂ) * deriv u r') =ᶠ[𝓝 r]
      fun r' : ℝ ↦ ((Real.sqrt (schwarzschildLapse (2 * M) r') : ℝ) : ℂ) * deriv ubar r' -
        (((M / (r' ^ 2 * Real.sqrt (schwarzschildLapse (2 * M) r')) : ℝ) : ℂ)) * ubar r' := by
    filter_upwards [Ioi_mem_nhds hr, hubar.eventually (by simp)] with r' hr' hubar'
    have hr'0 : 0 < r' := hrs.trans hr'
    have hA' : 0 < schwarzschildLapse (2 * M) r' := schwarzschildLapse_pos hr'0 hr'
    have hsq' : 0 < Real.sqrt (schwarzschildLapse (2 * M) r') := Real.sqrt_pos.mpr hA'
    have hu_loc : u =ᶠ[𝓝 r']
        fun s ↦ ubar s / ((Real.sqrt (schwarzschildLapse (2 * M) s) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hr'] with s hs using hu s hs
    have hd_sq' : HasDerivAt (fun s : ℝ ↦ ((Real.sqrt (schwarzschildLapse (2 * M) s) : ℝ) : ℂ))
        ((((2 * M / r' ^ 2) / (2 * Real.sqrt (schwarzschildLapse (2 * M) r')) : ℝ) : ℂ)) r' :=
      (hasDerivAt_sqrt_schwarzschildLapse hr'0 hr').ofReal_comp
    have hd_u' : HasDerivAt
        (fun s ↦ ubar s / ((Real.sqrt (schwarzschildLapse (2 * M) s) : ℝ) : ℂ))
        ((deriv ubar r' * ((Real.sqrt (schwarzschildLapse (2 * M) r') : ℝ) : ℂ) -
            ubar r' * ((((2 * M / r' ^ 2) /
              (2 * Real.sqrt (schwarzschildLapse (2 * M) r')) : ℝ) : ℂ))) /
          ((Real.sqrt (schwarzschildLapse (2 * M) r') : ℝ) : ℂ) ^ 2) r' :=
      ((hubar'.differentiableAt (by norm_num)).hasDerivAt).div hd_sq'
        (Complex.ofReal_ne_zero.mpr hsq'.ne')
    rw [hu_loc.deriv_eq, hd_u'.deriv]
    have hsq_eq : ((Real.sqrt (schwarzschildLapse (2 * M) r') : ℝ) : ℂ) ^ 2 =
        (schwarzschildLapse (2 * M) r' : ℂ) := by exact_mod_cast Real.sq_sqrt hA'.le
    have hsqC : ((Real.sqrt (schwarzschildLapse (2 * M) r') : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsq'.ne'
    have hr'C : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'0.ne'
    have hAC' : (schwarzschildLapse (2 * M) r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA'.ne'
    rw [hsq_eq]; push_cast
    field_simp [hAC', hsqC, hr'C]
  have hd_sq : HasDerivAt (fun s : ℝ ↦ ((Real.sqrt (schwarzschildLapse (2 * M) s) : ℝ) : ℂ))
      ((((2 * M / r ^ 2) / (2 * Real.sqrt (schwarzschildLapse (2 * M) r)) : ℝ) : ℂ)) r :=
    (hasDerivAt_sqrt_schwarzschildLapse hr0 hr).ofReal_comp
  have hd_denom : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.sqrt (schwarzschildLapse (2 * M) s))
      (2 * r * Real.sqrt (schwarzschildLapse (2 * M) r) +
        r ^ 2 * ((2 * M / r ^ 2) / (2 * Real.sqrt (schwarzschildLapse (2 * M) r)))) r :=
    ((hasDerivAt_pow 2 r).mul (hasDerivAt_sqrt_schwarzschildLapse hr0 hr)).congr_deriv (by
      simp [pow_one])
  have hd_coef : HasDerivAt
      (fun s : ℝ ↦ ((M / (s ^ 2 * Real.sqrt (schwarzschildLapse (2 * M) s)) : ℝ) : ℂ))
      (((-(M * (2 * r * Real.sqrt (schwarzschildLapse (2 * M) r) +
          r ^ 2 * ((2 * M / r ^ 2) / (2 * Real.sqrt (schwarzschildLapse (2 * M) r))))) /
        (r ^ 2 * Real.sqrt (schwarzschildLapse (2 * M) r)) ^ 2 : ℝ) : ℂ)) r := by
    have hinv := hd_denom.inv (mul_pos (sq_pos_of_pos hr0) hsq_pos).ne'
    have hmul : HasDerivAt
        (fun s : ℝ ↦ M / (s ^ 2 * Real.sqrt (schwarzschildLapse (2 * M) s)))
        (M * (-(2 * r * Real.sqrt (schwarzschildLapse (2 * M) r) +
          r ^ 2 * ((2 * M / r ^ 2) / (2 * Real.sqrt (schwarzschildLapse (2 * M) r)))) /
          (r ^ 2 * Real.sqrt (schwarzschildLapse (2 * M) r)) ^ 2)) r :=
      (hinv.const_mul M).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [Pi.inv_apply, div_eq_mul_inv])
    exact (hmul.congr_deriv (by ring)).ofReal_comp
  have hd_rhs : HasDerivAt
      (fun r' : ℝ ↦ ((Real.sqrt (schwarzschildLapse (2 * M) r') : ℝ) : ℂ) * deriv ubar r' -
        (((M / (r' ^ 2 * Real.sqrt (schwarzschildLapse (2 * M) r')) : ℝ) : ℂ)) * ubar r')
      ((((2 * M / r ^ 2) / (2 * Real.sqrt (schwarzschildLapse (2 * M) r)) : ℝ) : ℂ) *
          deriv ubar r +
        ((Real.sqrt (schwarzschildLapse (2 * M) r) : ℝ) : ℂ) * deriv (deriv ubar) r -
        ((((-(M * (2 * r * Real.sqrt (schwarzschildLapse (2 * M) r) +
            r ^ 2 * ((2 * M / r ^ 2) / (2 * Real.sqrt (schwarzschildLapse (2 * M) r))))) /
          (r ^ 2 * Real.sqrt (schwarzschildLapse (2 * M) r)) ^ 2 : ℝ) : ℂ)) * ubar r +
          (((M / (r ^ 2 * Real.sqrt (schwarzschildLapse (2 * M) r)) : ℝ) : ℂ)) *
            deriv ubar r)) r :=
    (hd_sq.mul (differentiableAt_deriv_of_contDiffAt hubar).hasDerivAt).sub
      (hd_coef.mul (hubar.differentiableAt (by norm_num)).hasDerivAt)
  rw [Filter.EventuallyEq.deriv_eq hAu_ev, hd_rhs.deriv, hu r hr, reggeWheelerVeff_def,
    schwarzschildExactPotential_def]
  have hsq_eq : ((Real.sqrt (schwarzschildLapse (2 * M) r) : ℝ) : ℂ) ^ 2 =
      (schwarzschildLapse (2 * M) r : ℂ) := by exact_mod_cast Real.sq_sqrt hA_pos.le
  have hsqC : ((Real.sqrt (schwarzschildLapse (2 * M) r) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hrm : (r : ℂ) - 2 * (M : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hr).ne'
  have hA_def : (schwarzschildLapse (2 * M) r : ℂ) = ((r : ℂ) - 2 * (M : ℂ)) / (r : ℂ) := by
    rw [schwarzschildLapse_def]; push_cast; field_simp [hrC]
  have h1m_eq : (1 : ℂ) - 2 * (M : ℂ) / (r : ℂ) = ((r : ℂ) - 2 * (M : ℂ)) / (r : ℂ) := by
    field_simp [hrC]
  push_cast
  set s : ℂ := ((Real.sqrt (schwarzschildLapse (2 * M) r) : ℝ) : ℂ)
  have hs2 : s ^ 2 = ((r : ℂ) - 2 * (M : ℂ)) / (r : ℂ) := by rw [hsq_eq, hA_def]
  rw [hA_def, h1m_eq]
  field_simp [hrC, hsqC, hrm]
  rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
  field_simp [hrC]; ring

/-- Equivalence between the Regge–Wheeler equation for $u(r) = \bar{u}(r) / (1 - 2M/r)^{1/2}$
and the Liouville-transformed equation $\bar{u}''(r) + Q(r) \bar{u}(r) = 0$ outside the horizon
($r > 2M > 0$). -/
theorem reggeWheeler_liouville_iff {M ω r : ℝ} (ℓ : ℕ) (hM : 0 < M) (hr : 2 * M < r)
    {u ubar : ℝ → ℂ} (hubar : ContDiffAt ℝ 2 ubar r)
    (hu : ∀ r' : ℝ, 2 * M < r' →
      u r' = ubar r' / ((Real.sqrt (schwarzschildLapse (2 * M) r') : ℝ) : ℂ)) :
    ((schwarzschildLapse (2 * M) r : ℂ) *
        deriv (fun r' ↦ (schwarzschildLapse (2 * M) r' : ℂ) * deriv u r') r) +
      ((ω ^ 2 - reggeWheelerVeff (2 * M) ℓ r : ℝ) : ℂ) * u r = 0 ↔
      deriv (deriv ubar) r + ((schwarzschildExactPotential M ω ℓ r : ℝ) : ℂ) * ubar r = 0 := by
  rw [reggeWheeler_liouville_eq ℓ hM hr hubar hu, mul_eq_zero, or_iff_right]
  have hrs : 0 < 2 * M := by positivity
  have hA : 0 < schwarzschildLapse (2 * M) r := schwarzschildLapse_pos (hrs.trans hr) hr
  exact Complex.ofReal_ne_zero.mpr (mul_pos hA (Real.sqrt_pos.mpr hA)).ne'

/-- Large-$r$ $O(r^{-3})$ asymptotic expansion of the Liouville-transformed Schwarzschild
effective potential:
$Q(r) = \omega^2 + \frac{4M\omega^2}{r} + \frac{12 M^2 \omega^2}{r^2}
- \frac{\ell(\ell+1)}{r^2} + O(r^{-3})$ as $r \to +\infty$. -/
theorem isBigO_schwarzschildExactPotential_sub_expansion (M ω : ℝ) (ℓ : ℕ) :
    (fun r : ℝ ↦ schwarzschildExactPotential M ω ℓ r -
        (ω ^ 2 + 4 * M * ω ^ 2 / r + 12 * M ^ 2 * ω ^ 2 / r ^ 2 -
          (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2))
      =O[atTop] fun r : ℝ ↦ r ^ (-3 : ℤ) := by
  let g : ℝ → ℝ := fun r ↦
    (ω ^ 2 * (8 * M ^ 3) * (4 - 6 * M / r) -
      2 * M * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - 2 * M / r) + M ^ 2 / r) / (1 - 2 * M / r) ^ 2
  have hlim_inv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim_2M : Tendsto (fun r : ℝ ↦ 2 * M / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlim_inv.const_mul (2 * M)
  have hlim_6M : Tendsto (fun r : ℝ ↦ 6 * M / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlim_inv.const_mul (6 * M)
  have hlim_M2 : Tendsto (fun r : ℝ ↦ M ^ 2 / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlim_inv.const_mul (M ^ 2)
  have hlim_den : Tendsto (fun r : ℝ ↦ (1 - 2 * M / r) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_2M).pow 2
  have hlim_g : Tendsto g atTop
      (𝓝 (ω ^ 2 * (8 * M ^ 3) * 4 - 2 * M * (ℓ : ℝ) * ((ℓ : ℝ) + 1))) := by
    have hnum : Tendsto (fun r : ℝ ↦ ω ^ 2 * (8 * M ^ 3) * (4 - 6 * M / r) -
        2 * M * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - 2 * M / r) + M ^ 2 / r) atTop
        (𝓝 (ω ^ 2 * (8 * M ^ 3) * (4 - 0) -
          2 * M * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (1 - 0) + 0)) :=
      ((((tendsto_const_nhds (x := (4 : ℝ))).sub hlim_6M).const_mul _).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_2M).const_mul _)).add hlim_M2
    dsimp only [g]
    simpa [Pi.div_def] using hnum.div hlim_den one_ne_zero
  refine ((hlim_g.isBigO_one ℝ).mul
      (Asymptotics.isBigO_refl (fun r : ℝ ↦ r ^ (-3 : ℤ)) atTop)).congr' ?_
    (Filter.Eventually.of_forall fun r ↦ by simp)
  have hden_ev : ∀ᶠ r : ℝ in atTop, 1 - 2 * M / r ≠ 0 := by
    filter_upwards [hlim_2M.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr
    linarith
  filter_upwards [Ioi_mem_atTop (0 : ℝ), hden_ev] with r (hr : 0 < r) hden
  rw [schwarzschildExactPotential_def]
  dsimp only [g]
  set d : ℝ := r - 2 * M
  have hd : d ≠ 0 := fun h0 ↦ hden (by
    rw [show 1 - 2 * M / r = d / r by dsimp only [d]; field_simp [hr.ne'], h0, zero_div])
  rw [show r ^ (-3 : ℤ) = (r ^ 3)⁻¹ by rw [zpow_neg]; norm_cast,
    show 1 - 2 * M / r = d / r by dsimp only [d]; field_simp [hr.ne']]
  field_simp [hr.ne', hd]
  dsimp only [d]; ring

/-- The long-wavelength dominance condition $12 (M \omega)^2 < \ell(\ell + 1)$ requires
$\ell \ge 1$. -/
theorem one_le_of_longWavelength_dominance {M ω : ℝ} {ℓ : ℕ}
    (hdom : 12 * (M * ω) ^ 2 < (ℓ : ℝ) * ((ℓ : ℝ) + 1)) : 1 ≤ ℓ := by
  by_contra h
  have h0 : ℓ = 0 := by omega
  subst h0
  simp only [Nat.cast_zero, zero_mul] at hdom
  linarith [sq_nonneg (M * ω)]

/-- In the long-wavelength regime $12 (M \omega)^2 < \ell(\ell + 1)$, the centrifugal potential
term strictly dominates the $12 M^2 \omega^2 / r^2$ term at every radius $r \neq 0$. -/
theorem longWavelength_centrifugal_dominance {M ω r : ℝ} {ℓ : ℕ}
    (hdom : 12 * (M * ω) ^ 2 < (ℓ : ℝ) * ((ℓ : ℝ) + 1)) (hr : r ≠ 0) :
    12 * M ^ 2 * ω ^ 2 / r ^ 2 < (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 := by
  have hnum : 12 * M ^ 2 * ω ^ 2 < (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    simpa [mul_pow, mul_assoc] using hdom
  exact div_lt_div_of_pos_right hnum (sq_pos_of_ne_zero hr)

/-! ### 4. Long-Wavelength Coulomb Equivalence and Asymptotic Partial-Wave Solution -/

/-- Rescaling equivalence between the long-wavelength Schwarzschild radial equation in $r$ and
the dimensionless Coulomb wave equation in $\rho = \omega r$ with coupling
$\gamma = -2 M \omega$. -/
theorem longWavelengthODE_rescale_iff {M ω r : ℝ} (ℓ : ℕ) (hω : ω ≠ 0) (hr : r ≠ 0)
    {ubar utilde : ℝ → ℂ} (hutilde : ContDiffAt ℝ 2 utilde (ω * r))
    (hubar : ∀ s : ℝ, ubar s = utilde (ω * s)) :
    deriv (deriv ubar) r +
        ((ω ^ 2 + 4 * M * ω ^ 2 / r - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * ubar r = 0 ↔
      deriv (deriv utilde) (ω * r) +
        ((1 - 2 * (-2 * M * ω) / (ω * r) -
          (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (ω * r) ^ 2 : ℝ) : ℂ) * utilde (ω * r) = 0 := by
  have hlin (s : ℝ) : HasDerivAt (fun t : ℝ ↦ ω * t) ω s := by
    simpa using (hasDerivAt_id s).const_mul ω
  have hcont : ContinuousAt (fun t : ℝ ↦ ω * t) r := (hlin r).continuousAt
  have hd1_ev : deriv ubar =ᶠ[𝓝 r] fun s : ℝ ↦ (ω : ℂ) * deriv utilde (ω * s) := by
    filter_upwards [hcont.eventually (hutilde.eventually (by simp))] with s hs
    have hc : HasDerivAt (fun t : ℝ ↦ utilde (ω * t)) (ω • deriv utilde (ω * s)) s :=
      ((hs.differentiableAt (by norm_num)).hasDerivAt).scomp s (hlin s)
    rw [funext hubar, hc.deriv, Complex.real_smul]
  have hd2_eq : deriv (deriv ubar) r = ((ω : ℂ) ^ 2) * deriv (deriv utilde) (ω * r) := by
    rw [Filter.EventuallyEq.deriv_eq hd1_ev]
    have hc : HasDerivAt (fun s : ℝ ↦ deriv utilde (ω * s))
        (ω • deriv (deriv utilde) (ω * r)) r :=
      (differentiableAt_deriv_of_contDiffAt hutilde).hasDerivAt.scomp r (hlin r)
    rw [(hc.const_mul (ω : ℂ)).deriv, Complex.real_smul]; ring
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [hd2_eq, hubar r]
  conv_rhs => rw [← mul_right_inj' (pow_ne_zero 2 hωC), mul_zero]
  suffices (ω : ℂ) ^ 2 * deriv (deriv utilde) (ω * r) +
        ((ω ^ 2 + 4 * M * ω ^ 2 / r - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) *
          utilde (ω * r) =
      ((ω : ℂ) ^ 2) * (deriv (deriv utilde) (ω * r) +
        ((1 - 2 * (-2 * M * ω) / (ω * r) -
          (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (ω * r) ^ 2 : ℝ) : ℂ) * utilde (ω * r)) by
    rw [this]
  push_cast; field_simp [hωC, hrC]; ring

/-- Shifted radial coordinate relation $r_c = \rho_c(-2 M \omega, \omega r) / \omega$ for
$\omega \neq 0$. -/
theorem coulombRadialCoord_div_eq_schwarzschildCoulombCoord (M : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (r : ℝ) :
    coulombRadialCoord (-2 * M * ω) (ω * r) / ω = schwarzschildCoulombCoord M ω r := by
  rw [coulombRadialCoord_def, schwarzschildCoulombCoord_def, ← mul_assoc 2 ω r]
  field_simp [hω]; ring

/-- Shifted phase coordinate identity $\omega r_c(M, \omega, r) = \rho_c(-2 M \omega, \omega r)$.
-/
theorem mul_schwarzschildCoulombCoord_eq_coulombRadialCoord (M ω r : ℝ) :
    ω * schwarzschildCoulombCoord M ω r = coulombRadialCoord (-2 * M * ω) (ω * r) := by
  rw [schwarzschildCoulombCoord_def, coulombRadialCoord_def, ← mul_assoc 2 ω r]; ring

/-- Real Schwarzschild long-wavelength scattering phase shift
$\delta_\ell = \arg \Gamma(\ell + 1 - 2 i M \omega)$. -/
noncomputable def schwarzschildPhaseShift (M ω : ℝ) (ℓ : ℕ) : ℝ :=
  Complex.arg (Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * ((-2 * M * ω : ℝ) : ℂ)))

/-- Defining formula for `schwarzschildPhaseShift`. -/
lemma schwarzschildPhaseShift_def (M ω : ℝ) (ℓ : ℕ) :
    schwarzschildPhaseShift M ω ℓ =
      Complex.arg (Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * ((-2 * M * ω : ℝ) : ℂ))) := by rfl

/-- Phase-factor identity
$e^{2 i \delta_\ell} = \Gamma(\ell + 1 + i\gamma) / \Gamma(\ell + 1 - i\gamma)$ for
$\gamma = -2 M \omega$. -/
theorem exp_two_mul_I_schwarzschildPhaseShift (M ω : ℝ) (ℓ : ℕ) :
    Complex.exp (2 * Complex.I * (schwarzschildPhaseShift M ω ℓ : ℂ)) =
      coulombPhaseFactor ℓ (-2 * M * ω) := by
  rw [schwarzschildPhaseShift_def, ← coulombPhaseShift_def]
  exact exp_two_mul_I_coulombPhaseShift ℓ (-2 * M * ω)

/-- Regular long-wavelength Liouville-rescaled Schwarzschild partial wave
$\bar{u}_\ell(r) = \Psi_\ell(\omega r)$ with coupling $\gamma = -2 M \omega$ and scattering
normalization constant $C(\ell, \gamma)$. -/
noncomputable def schwarzschildLongWavelengthUbar (M ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  regularCoulombRadial (coulombNormConst ℓ (-2 * M * ω)) ℓ (-2 * M * ω) (ω * r)

/-- Defining formula for `schwarzschildLongWavelengthUbar`. -/
lemma schwarzschildLongWavelengthUbar_def (M ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    schwarzschildLongWavelengthUbar M ω ℓ r =
      regularCoulombRadial (coulombNormConst ℓ (-2 * M * ω)) ℓ (-2 * M * ω) (ω * r) := by rfl

/-- Regular long-wavelength Schwarzschild radial mode
$u_\ell(r) = \omega^{-1} \bar{u}_\ell(r) / (1 - 2 M / r)^{1/2}$ normalized so that $u_\ell / r$
matches the incoming and outgoing partial-wave asymptotics. -/
noncomputable def schwarzschildLongWavelengthU (M ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  ((ω : ℂ))⁻¹ * schwarzschildLongWavelengthUbar M ω ℓ r /
    ((Real.sqrt (schwarzschildLapse (2 * M) r) : ℝ) : ℂ)

/-- Defining formula for `schwarzschildLongWavelengthU`. -/
lemma schwarzschildLongWavelengthU_def (M ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    schwarzschildLongWavelengthU M ω ℓ r =
      ((ω : ℂ))⁻¹ * schwarzschildLongWavelengthUbar M ω ℓ r /
        ((Real.sqrt (schwarzschildLapse (2 * M) r) : ℝ) : ℂ) := by rfl

/-- The regular long-wavelength mode `schwarzschildLongWavelengthUbar M ω ℓ` is an exact solution
of the long-wavelength Schwarzschild radial ODE at every $r \neq 0$ for $\omega \neq 0$. -/
theorem schwarzschildLongWavelengthUbar_ode (M : ℝ) {ω r : ℝ} (ℓ : ℕ) (hω : ω ≠ 0) (hr : r ≠ 0) :
    deriv (deriv (schwarzschildLongWavelengthUbar M ω ℓ)) r +
      ((ω ^ 2 + 4 * M * ω ^ 2 / r - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) *
        schwarzschildLongWavelengthUbar M ω ℓ r = 0 := by
  let γ : ℝ := -2 * M * ω
  rw [longWavelengthODE_rescale_iff ℓ hω hr
    ((contDiff_regularCoulombRadial (coulombNormConst ℓ γ) ℓ γ).contDiffAt.of_le (by norm_num))
    (fun s ↦ schwarzschildLongWavelengthUbar_def M ω ℓ s)]
  exact regularCoulombRadial_ode (coulombNormConst ℓ γ) ℓ γ (mul_ne_zero hω hr)

/-- Large-$r$ $O(r^{-2})$ asymptotic partial-wave expansion of $\bar{u}_\ell(r) / (\omega r)$
in terms of the shifted Schwarzschild coordinate $r_c(M, \omega, r)$ and phase factor
$e^{2 i \delta_\ell} = \Gamma(\ell + 1 - 2 i M \omega) / \Gamma(\ell + 1 + 2 i M \omega)$. -/
theorem isBigO_schwarzschildLongWavelengthUbar_div_sub_asymptotic (M : ℝ) {ω : ℝ} (hω : 0 < ω)
    (ℓ : ℕ) :
    (fun r : ℝ ↦ schwarzschildLongWavelengthUbar M ω ℓ r / ((ω * r : ℝ) : ℂ) -
        ((2 * (ℓ : ℂ) + 1) / (2 * Complex.I * ((ω * r : ℝ) : ℂ))) *
          ((-1 : ℂ) ^ (ℓ + 1) *
              Complex.exp (-Complex.I * ((ω * schwarzschildCoulombCoord M ω r : ℝ) : ℂ)) +
            coulombPhaseFactor ℓ (-2 * M * ω) *
              Complex.exp (Complex.I * ((ω * schwarzschildCoulombCoord M ω r : ℝ) : ℂ))))
      =O[atTop] fun r : ℝ ↦ r ^ (-2 : ℤ) := by
  have hcomp := (isBigO_coulombPartialWave_sub_asymptotic ℓ (-2 * M * ω)).comp_tendsto
    (Filter.Tendsto.const_mul_atTop hω tendsto_id)
  have hscale : (fun r : ℝ ↦ (ω * r) ^ (-2 : ℤ)) =O[atTop] fun r : ℝ ↦ r ^ (-2 : ℤ) := by
    refine ((Asymptotics.isBigO_refl (fun r : ℝ ↦ r ^ (-2 : ℤ)) atTop).const_mul_left
      (ω ^ (-2 : ℤ))).congr' ?_ EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun r ↦ (mul_zpow ω r (-2 : ℤ)).symm
  refine (hcomp.trans hscale).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
  dsimp only [Function.comp_apply, id_eq]
  rw [coulombPartialWave_eq_div ℓ (-2 * M * ω) (mul_pos hω hr).ne',
    schwarzschildLongWavelengthUbar_def, mul_schwarzschildCoulombCoord_eq_coulombRadialCoord]

/-- Large-$r$ $O(r^{-2})$ asymptotic partial-wave expansion of the long-wavelength Schwarzschild
radial wave $u_\ell(r) / r$, showing that the Liouville factor $(1 - 2M/r)^{-1/2} = 1 + O(r^{-1})$
leaves the leading $O(r^{-1})$ incoming and phase-shifted outgoing spherical waves unchanged. -/
theorem isBigO_schwarzschildLongWavelengthU_div_sub_asymptotic (M : ℝ) {ω : ℝ} (hω : 0 < ω)
    (ℓ : ℕ) :
    (fun r : ℝ ↦ schwarzschildLongWavelengthU M ω ℓ r / (r : ℂ) -
        ((2 * (ℓ : ℂ) + 1) / (2 * Complex.I * ((ω * r : ℝ) : ℂ))) *
          ((-1 : ℂ) ^ (ℓ + 1) *
              Complex.exp (-Complex.I * ((ω * schwarzschildCoulombCoord M ω r : ℝ) : ℂ)) +
            coulombPhaseFactor ℓ (-2 * M * ω) *
              Complex.exp (Complex.I * ((ω * schwarzschildCoulombCoord M ω r : ℝ) : ℂ))))
      =O[atTop] fun r : ℝ ↦ r ^ (-2 : ℤ) := by
  let asymp : ℝ → ℂ := fun r ↦
    ((2 * (ℓ : ℂ) + 1) / (2 * Complex.I * ((ω * r : ℝ) : ℂ))) *
      ((-1 : ℂ) ^ (ℓ + 1) *
          Complex.exp (-Complex.I * ((ω * schwarzschildCoulombCoord M ω r : ℝ) : ℂ)) +
        coulombPhaseFactor ℓ (-2 * M * ω) *
          Complex.exp (Complex.I * ((ω * schwarzschildCoulombCoord M ω r : ℝ) : ℂ)))
  have h1 : (fun r : ℝ ↦ schwarzschildLongWavelengthUbar M ω ℓ r / ((ω * r : ℝ) : ℂ) - asymp r)
      =O[atTop] fun r : ℝ ↦ r ^ (-2 : ℤ) :=
    isBigO_schwarzschildLongWavelengthUbar_div_sub_asymptotic M hω ℓ
  have hasymp_O : asymp =O[atTop] fun r : ℝ ↦ r ^ (-1 : ℤ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(2 * (ℓ : ℝ) + 1) / ω, ?_⟩
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
    dsimp only [asymp]
    have hbr : ‖(-1 : ℂ) ^ (ℓ + 1) *
          Complex.exp (-Complex.I * ((ω * schwarzschildCoulombCoord M ω r : ℝ) : ℂ)) +
        coulombPhaseFactor ℓ (-2 * M * ω) *
          Complex.exp (Complex.I * ((ω * schwarzschildCoulombCoord M ω r : ℝ) : ℂ))‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        show -Complex.I * ((ω * schwarzschildCoulombCoord M ω r : ℝ) : ℂ) =
          ((-(ω * schwarzschildCoulombCoord M ω r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_mul, norm_coulombPhaseFactor, one_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [norm_mul, norm_div, show 2 * (ℓ : ℂ) + 1 = ((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ) + 1),
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos hω hr).le, zpow_neg_one, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    calc (2 * (ℓ : ℝ) + 1) / (2 * (ω * r)) * _ ≤ (2 * (ℓ : ℝ) + 1) / (2 * (ω * r)) * 2 :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = (2 * (ℓ : ℝ) + 1) / ω * r⁻¹ := by field_simp [hω.ne', hr.ne']
  have hinv_O : (fun r : ℝ ↦ r ^ (-2 : ℤ)) =O[atTop] fun r : ℝ ↦ r ^ (-1 : ℤ) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with r (hr : 1 ≤ r)
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    rw [one_mul, zpow_neg_one, show r ^ (-2 : ℤ) = (r ^ 2)⁻¹ by rw [zpow_neg]; norm_cast,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg r)),
      Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    exact inv_anti₀ hr0 (by nlinarith)
  have hubar_O : (fun r : ℝ ↦ schwarzschildLongWavelengthUbar M ω ℓ r / ((ω * r : ℝ) : ℂ))
      =O[atTop] fun r : ℝ ↦ r ^ (-1 : ℤ) := by
    simpa [sub_add_cancel] using (h1.trans hinv_O).add hasymp_O
  have hsqrt_O : (fun r : ℝ ↦ (((Real.sqrt (schwarzschildLapse (2 * M) r))⁻¹ - 1 : ℝ) : ℂ))
      =O[atTop] fun r : ℝ ↦ r ^ (-1 : ℤ) := by
    have hlim_2M : Tendsto (fun r : ℝ ↦ 2 * M / r) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 * M)
    have hlim_A : Tendsto (fun r : ℝ ↦ schwarzschildLapse (2 * M) r) atTop (𝓝 1) := by
      simpa [schwarzschildLapse_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_2M
    have hlim_sq : Tendsto (fun r : ℝ ↦ Real.sqrt (schwarzschildLapse (2 * M) r)) atTop (𝓝 1) := by
      have h := (Real.continuous_sqrt.tendsto 1).comp hlim_A
      simpa [Function.comp_def] using h
    have hlim_rat : Tendsto
        (fun r : ℝ ↦ 2 * M / (Real.sqrt (schwarzschildLapse (2 * M) r) *
          (1 + Real.sqrt (schwarzschildLapse (2 * M) r)))) atTop (𝓝 (2 * M / (1 * (1 + 1)))) :=
      tendsto_const_nhds.div (hlim_sq.mul (tendsto_const_nhds.add hlim_sq)) (by norm_num)
    have hrat_O := (hlim_rat.isBigO_one ℝ).mul
      (Asymptotics.isBigO_refl (fun r : ℝ ↦ r ^ (-1 : ℤ)) atTop)
    have hreal_O : (fun r : ℝ ↦ (Real.sqrt (schwarzschildLapse (2 * M) r))⁻¹ - 1)
        =O[atTop] fun r : ℝ ↦ r ^ (-1 : ℤ) := by
      refine hrat_O.congr' ?_ (Filter.Eventually.of_forall fun r ↦ by simp)
      filter_upwards [Ioi_mem_atTop (0 : ℝ),
        hlim_A.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r (hr : 0 < r) hA
      have hsq : 0 < Real.sqrt (schwarzschildLapse (2 * M) r) := Real.sqrt_pos.mpr hA
      have h1sq : 1 + Real.sqrt (schwarzschildLapse (2 * M) r) ≠ 0 := by positivity
      have hsq2 : Real.sqrt (schwarzschildLapse (2 * M) r) ^ 2 * r = r - 2 * M := by
        rw [Real.sq_sqrt hA.le, schwarzschildLapse_def]; field_simp [hr.ne']
      rw [zpow_neg_one]; field_simp [hr.ne', hsq.ne', h1sq]
      linear_combination hsq2
    rw [Asymptotics.isBigO_iff] at hreal_O ⊢
    rcases hreal_O with ⟨C, hC⟩
    exact ⟨C, by filter_upwards [hC] with r hr; rw [Complex.norm_real]; exact hr⟩
  have hprod_O : (fun r : ℝ ↦ (schwarzschildLongWavelengthUbar M ω ℓ r / ((ω * r : ℝ) : ℂ)) *
      (((Real.sqrt (schwarzschildLapse (2 * M) r))⁻¹ - 1 : ℝ) : ℂ))
      =O[atTop] fun r : ℝ ↦ r ^ (-2 : ℤ) := by
    refine (hubar_O.mul hsqrt_O).congr' EventuallyEq.rfl ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
    rw [← zpow_add₀ hr.ne']; norm_num
  refine (h1.add hprod_O).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
  change (schwarzschildLongWavelengthUbar M ω ℓ r / ((ω * r : ℝ) : ℂ) - asymp r) +
      (schwarzschildLongWavelengthUbar M ω ℓ r / ((ω * r : ℝ) : ℂ)) *
        (((Real.sqrt (schwarzschildLapse (2 * M) r))⁻¹ - 1 : ℝ) : ℂ) =
    schwarzschildLongWavelengthU M ω ℓ r / (r : ℂ) - asymp r
  rw [schwarzschildLongWavelengthU_def]
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  set s : ℂ := ((Real.sqrt (schwarzschildLapse (2 * M) r) : ℝ) : ℂ)
  field_simp [hωC, hrC]; ring

end Papers.arxiv_2211_14113

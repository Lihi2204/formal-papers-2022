module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Duchemin, Jens Eggers, "MARS : a
   Method for the Adaptive Removal of Stiffness in PDEs", arXiv:2207.10646,
   https://arxiv.org/abs/2207.10646, DOI: https://doi.org/10.1016/j.jcp.2022.111624. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One-Dimensional Thin Film Flow with van der Waals Forces

Formalization of Section 3 of Duchemin and Eggers (2022), *MARS: a Method for the
Adaptive Removal of Stiffness in PDEs* (`arXiv:2207.10646`), covering the capillary-van der
Waals non-dimensionalization of the thin-film lubrication equation, linear stability dispersion
relation and Rayleigh maximum-growth mode, second-order centered finite-difference spatial
discretization, and frozen-coefficient von Neumann stability analysis.

## Main declarations

* `thinFilmLengthScale`, `thinFilmTimeScale`: characteristic capillary-van der Waals length
  scale `L = √(A / (2 * π * γ))` and viscous-capillary time scale `T = 3 * η * L / γ`.
* `thinFilmDimRhs`, `thinFilmDimensionlessRhs`, `thinFilmDimensionlessRhsℂ`,
  `thinFilm_nondim_scaling`: real and complex thin-film evolution operators and rescaling.
* `thinFilmDispersion`, `thinFilm_linearized_operator_cos`,
  `thinFilm_linearized_operator_exp`, `thinFilm_dispersion_relation_exp`: linear stability
  dispersion relation `ω(k) = -h0^3 * k^4 + k^2 / h0` for cosine and complex exponential modes.
* `thinFilm_rayleigh_mode_iff`, `thinFilm_rayleigh_global_max`, `thinFilmInitialHeight`:
  Rayleigh critical thickness `h0 = 2^(-1/4) * (2 * π)^(-1/2)` at `k = 2 * π` and periodic
  initial condition `h0 + A * cos(2 * π * x)`.
* `thinFilmDiscreteRhs`, `thinFilmDiscreteCapillaryRhs`, `thinFilmFourthOrderDiscrete`,
  `thinFilmDiscreteRhs_linearized_deriv`, `thinFilmDiscreteCapillary_linearized_deriv`:
  second-order centered finite-difference discretization on `ZMod N` and its linearization.
* `thinFilmEigenvalue`, `thinFilmFourthOrderDiscrete_fourier_mode`,
  `thinFilmInitialDampingCoeff`, `tendsto_thinFilm_damping_ratio_zero`,
  `thinFilm_critical_damping_sufficient`: discrete von Neumann eigenvalue `e(k)`, small-`k`
  limit `(32 / 3) * π^4 * hBar^3`, and second-order damping bound.
* `thinFilmExplicitCutoff`, `thinFilmEigenvalueAsymptote`,
  `thinFilmEigenvalueAsymptote_cutoff_eq`, `thinFilmEigenvalue_lt_explicit_cutoff`,
  `thinFilmEigenvalue_nat_lt_explicit_cutoff`: explicit stability cutoff `k_e` and asymptote.

## Source correspondence

* : `thinFilmDimRhs`
* : `thinFilmLengthScale`, `thinFilmTimeScale`, `thinFilmDimensionlessRhs`,
  `thinFilmDimensionlessRhsℂ`, `thinFilm_nondim_scaling`
* , : `thinFilmDispersion`, `thinFilm_linearized_operator_cos`,
  `thinFilm_linearized_operator_exp`, `thinFilm_dispersion_relation_exp`,
  `thinFilm_rayleigh_mode_iff`, `thinFilm_rayleigh_global_max`, `thinFilmInitialHeight`
* : `thinFilmDiscreteRhs`, `thinFilmDiscreteCapillaryRhs`,
  `thinFilmDiscreteRhs_linearized_deriv`
* , : `thinFilmFourthOrderDiscrete`,
  `thinFilmDiscreteCapillary_linearized_deriv`, `thinFilmFourthOrderDiscrete_const_add`,
  `thinFilmEigenvalue`, `thinFilmFourthOrderDiscrete_fourier_mode`
* : `thinFilmEigenvalue_nonneg`, `thinFilmEigenvalue_le_small_k`,
  `thinFilmInitialDampingCoeff`, `tendsto_thinFilm_damping_ratio_zero`,
  `thinFilm_initial_damping_sufficient`, `thinFilm_critical_damping_sufficient`
* : `thinFilmExplicitCutoff`, `thinFilmEigenvalueAsymptote`,
  `thinFilmEigenvalueAsymptote_cutoff_eq`, `thinFilmEigenvalue_lt_explicit_cutoff`,
  `thinFilmEigenvalue_nat_lt_explicit_cutoff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_10646

/-! ### Non-dimensionalization of the thin-film lubrication equation -/

/-- Characteristic capillary-van der Waals length scale `L = √(A / (2 * π * γ))`
for a thin liquid film with Hamaker constant `A` and surface tension `γ`. -/
noncomputable def thinFilmLengthScale (A gamma : ℝ) : ℝ :=
  Real.sqrt (A / (2 * Real.pi * gamma))

/-- Characteristic viscous-capillary time scale `T = 3 * η * L / γ` for dynamic
viscosity `η`, surface tension `γ`, and length scale `L`. -/
noncomputable def thinFilmTimeScale (eta gamma L : ℝ) : ℝ :=
  3 * eta * L / gamma

/-- Dimensional evolution operator for a one-dimensional thin liquid film with
dynamic viscosity `η`, surface tension `γ`, and Hamaker constant `A`:
`-∂_x ((h^3 / (3 * η)) * ∂_x (γ * ∂_x^2 h - A / (6 * π * h^3)))`. -/
noncomputable def thinFilmDimRhs (eta gamma A : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y ↦ (h y ^ 3 / (3 * eta)) *
    deriv (fun z ↦ gamma * deriv (deriv h) z - A / (6 * Real.pi * h z ^ 3)) y) x

/-- Dimensionless evolution operator for a one-dimensional thin liquid film
with van der Waals forces: `-∂_x (h^3 * ∂_x^3 h + ∂_x h / h)`. -/
noncomputable def thinFilmDimensionlessRhs (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y ↦ h y ^ 3 * deriv (deriv (deriv h)) y + deriv h y / h y) x

/-- Complex-valued dimensionless evolution operator for a one-dimensional thin liquid
film with van der Waals forces: `-∂_x (h^3 * ∂_x^3 h + ∂_x h / h)`. -/
noncomputable def thinFilmDimensionlessRhsℂ (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (fun y ↦ h y ^ 3 * deriv (deriv (deriv h)) y + deriv h y / h y) x

/-- Positivity of the characteristic length scale when `A > 0` and `γ > 0`. -/
theorem thinFilmLengthScale_pos {A gamma : ℝ} (hA : 0 < A) (hgamma : 0 < gamma) :
    0 < thinFilmLengthScale A gamma := by
  unfold thinFilmLengthScale; positivity

/-- Square of the characteristic length scale when `A ≥ 0` and `γ ≥ 0`. -/
theorem thinFilmLengthScale_sq {A gamma : ℝ} (hA : 0 ≤ A) (hgamma : 0 ≤ gamma) :
    thinFilmLengthScale A gamma ^ 2 = A / (2 * Real.pi * gamma) := by
  unfold thinFilmLengthScale; exact Real.sq_sqrt (by positivity)

private lemma hasDerivAt_rescaled_eval {f : ℝ → ℝ} (hf : Differentiable ℝ f) (L x : ℝ) :
    HasDerivAt (fun z ↦ f (z / L)) (deriv f (x / L) * L⁻¹) x := by
  have h1 : HasDerivAt (fun z ↦ z * L⁻¹) L⁻¹ x := by
    simpa using (hasDerivAt_id x).mul_const L⁻¹
  have h2 : HasDerivAt (fun z ↦ f (z * L⁻¹)) (deriv f (x * L⁻¹) * L⁻¹) x :=
    (hf (x * L⁻¹)).hasDerivAt.comp x h1
  simpa only [div_eq_mul_inv] using h2

private lemma deriv_rescaled_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f) {L : ℝ} (hL : L ≠ 0) :
    deriv (fun z ↦ L * f (z / L)) = fun z ↦ deriv f (z / L) := by
  ext z
  rw [((hasDerivAt_rescaled_eval hf L z).const_mul L).deriv]
  field_simp [hL]

private lemma deriv2_rescaled_eq {f : ℝ → ℝ}
    (hf0 : Differentiable ℝ f) (hf1 : Differentiable ℝ (deriv f)) {L : ℝ} (hL : L ≠ 0) :
    deriv (deriv (fun z ↦ L * f (z / L))) = fun z ↦ L⁻¹ * deriv (deriv f) (z / L) := by
  rw [deriv_rescaled_eq hf0 hL]
  ext z
  rw [(hasDerivAt_rescaled_eval hf1 L z).deriv, mul_comm]

/-- Rescaling space by `L = thinFilmLengthScale A gamma`, time by
`T = thinFilmTimeScale eta gamma L`, and film thickness by `h(x) = L * hTilde(x / L)`
transforms the dimensional thin-film operator into the dimensionless operator. -/
theorem thinFilm_nondim_scaling {eta gamma A xTilde : ℝ}
    (heta : 0 < eta) (hgamma : 0 < gamma) (hA : 0 < A)
    {hTilde : ℝ → ℝ} (hhTilde : ContDiff ℝ 4 hTilde) (hpos : ∀ x, 0 < hTilde x) :
    let L := thinFilmLengthScale A gamma
    let T := thinFilmTimeScale eta gamma L
    (T / L) * thinFilmDimRhs eta gamma A (fun x ↦ L * hTilde (x / L)) (L * xTilde) =
      thinFilmDimensionlessRhs hTilde xTilde := by
  intro L T
  have hLpos : 0 < L := thinFilmLengthScale_pos hA hgamma
  have hL : L ≠ 0 := hLpos.ne'
  have hLsq : L ^ 2 = A / (2 * Real.pi * gamma) := thinFilmLengthScale_sq hA.le hgamma.le
  have hA_eq : A = 2 * Real.pi * gamma * L ^ 2 := by
    rw [hLsq]; field_simp [hgamma.ne', Real.pi_ne_zero]
  have hf0 : Differentiable ℝ hTilde := hhTilde.differentiable (by decide)
  have hd1 : ContDiff ℝ 3 (deriv hTilde) := hhTilde.deriv'
  have hf1 : Differentiable ℝ (deriv hTilde) := hd1.differentiable (by decide)
  have hd2 : ContDiff ℝ 2 (deriv (deriv hTilde)) := hd1.deriv'
  have hf2 : Differentiable ℝ (deriv (deriv hTilde)) := hd2.differentiable (by decide)
  have hd3 : ContDiff ℝ 1 (deriv (deriv (deriv hTilde))) := hd2.deriv'
  have hf3 : Differentiable ℝ (deriv (deriv (deriv hTilde))) := hd3.differentiable (by decide)
  let h : ℝ → ℝ := fun x ↦ L * hTilde (x / L)
  have hh2 : deriv (deriv h) = fun z ↦ L⁻¹ * deriv (deriv hTilde) (z / L) :=
    deriv2_rescaled_eq hf0 hf1 hL
  have hinner : ∀ y : ℝ,
      deriv (fun z ↦ gamma * deriv (deriv h) z - A / (6 * Real.pi * h z ^ 3)) y =
        (gamma / L ^ 2) *
          (deriv (deriv (deriv hTilde)) (y / L) + deriv hTilde (y / L) / hTilde (y / L) ^ 4) := by
    intro y
    have hrewrite :
        (fun z ↦ gamma * deriv (deriv h) z - A / (6 * Real.pi * h z ^ 3)) =
          fun z ↦ (gamma / L) * deriv (deriv hTilde) (z / L) -
            (gamma / (3 * L)) * (hTilde (z / L) ^ 3)⁻¹ := by
      ext z
      rw [hh2]; dsimp only [h]; rw [hA_eq]
      have hhz : hTilde (z / L) ≠ 0 := (hpos (z / L)).ne'
      field_simp [hL, hhz, Real.pi_ne_zero]; ring
    rw [hrewrite]
    have hd_a := (hasDerivAt_rescaled_eval hf2 L y).const_mul (gamma / L)
    have hd_pow := (hasDerivAt_rescaled_eval hf0 L y).pow 3
    have hd_inv := hd_pow.inv (pow_ne_zero 3 (hpos (y / L)).ne')
    convert (hd_a.sub (hd_inv.const_mul (gamma / (3 * L)))).deriv using 1
    have hhy : hTilde (y / L) ≠ 0 := (hpos (y / L)).ne'
    dsimp only [Pi.pow_apply]; field_simp [hL, hhy]; ring
  have hflux_eq :
      (fun y ↦ (h y ^ 3 / (3 * eta)) *
        deriv (fun z ↦ gamma * deriv (deriv h) z - A / (6 * Real.pi * h z ^ 3)) y) =
        fun y ↦ (gamma * L / (3 * eta)) *
          (hTilde (y / L) ^ 3 * deriv (deriv (deriv hTilde)) (y / L) +
            deriv hTilde (y / L) / hTilde (y / L)) := by
    ext y
    rw [hinner y]; dsimp only [h]
    have hhy : hTilde (y / L) ≠ 0 := (hpos (y / L)).ne'
    field_simp [hL, heta.ne', hhy]
  let G : ℝ → ℝ := fun s ↦ hTilde s ^ 3 * deriv (deriv (deriv hTilde)) s + deriv hTilde s / hTilde s
  have hG_diff : Differentiable ℝ G := fun s ↦
    ((hf0 s).pow 3 |>.mul (hf3 s)).add ((hf1 s).div (hf0 s) (hpos s).ne')
  have houter :
      deriv (fun y ↦ (gamma * L / (3 * eta)) * G (y / L)) (L * xTilde) =
        (gamma / (3 * eta)) * deriv G xTilde := by
    have hd_G := (hasDerivAt_rescaled_eval hG_diff L (L * xTilde)).const_mul (gamma * L / (3 * eta))
    rw [hd_G.deriv, mul_div_cancel_left₀ xTilde hL]
    field_simp [hL, heta.ne']
  unfold thinFilmDimRhs thinFilmDimensionlessRhs
  rw [hflux_eq]
  change (T / L) * (-deriv (fun y ↦ (gamma * L / (3 * eta)) * G (y / L)) (L * xTilde)) =
    -deriv G xTilde
  rw [houter]; dsimp only [T, thinFilmTimeScale]; field_simp [hL, hgamma.ne', heta.ne']

/-! ### Linear stability dispersion relation and Rayleigh mode -/

/-- Linear stability growth rate `ω(k) = -h0^3 * k^4 + k^2 / h0` for sinusoidal
perturbations of wavenumber `k` around a flat film of thickness `h0`. -/
noncomputable def thinFilmDispersion (h0 k : ℝ) : ℝ :=
  -h0 ^ 3 * k ^ 4 + k ^ 2 / h0

private lemma hasDerivAt_cos_pert (h0 eps k x : ℝ) :
    HasDerivAt (fun w ↦ h0 + eps * Real.cos (k * w)) (-eps * k * Real.sin (k * x)) x := by
  have h1 : HasDerivAt (fun w : ℝ ↦ k * w) k x := by simpa using (hasDerivAt_id x).const_mul k
  have h2 : HasDerivAt (fun w : ℝ ↦ h0 + eps * Real.cos (k * w))
      (eps * (-Real.sin (k * x) * k)) x :=
    (((Real.hasDerivAt_cos (k * x)).comp x h1).const_mul eps).const_add h0
  convert h2 using 1; ring

private lemma hasDerivAt_sin_pert (c k x : ℝ) :
    HasDerivAt (fun w ↦ c * Real.sin (k * w)) (c * k * Real.cos (k * x)) x := by
  have h1 : HasDerivAt (fun w : ℝ ↦ k * w) k x := by simpa using (hasDerivAt_id x).const_mul k
  have h2 : HasDerivAt (fun w : ℝ ↦ c * Real.sin (k * w))
      (c * (Real.cos (k * x) * k)) x :=
    ((Real.hasDerivAt_sin (k * x)).comp x h1).const_mul c
  convert h2 using 1; ring

private lemma deriv_cos_perturbation {h0 : ℝ} (hh0 : 0 < h0) (k eps y : ℝ)
    (heps : |eps| < h0 / 2) :
    deriv (fun x ↦
      (h0 + eps * Real.cos (k * x)) ^ 3 *
        deriv (deriv (deriv (fun w ↦ h0 + eps * Real.cos (k * w)))) x +
      deriv (fun w ↦ h0 + eps * Real.cos (k * w)) x / (h0 + eps * Real.cos (k * x))) y =
    3 * (h0 + eps * Real.cos (k * y)) ^ 2 * (-eps * k * Real.sin (k * y)) *
      (eps * k ^ 3 * Real.sin (k * y)) +
    (h0 + eps * Real.cos (k * y)) ^ 3 * (eps * k ^ 4 * Real.cos (k * y)) +
    ((-eps * k ^ 2 * Real.cos (k * y)) * (h0 + eps * Real.cos (k * y)) -
      (-eps * k * Real.sin (k * y)) ^ 2) / (h0 + eps * Real.cos (k * y)) ^ 2 := by
  have hd1 : deriv (fun w ↦ h0 + eps * Real.cos (k * w)) = fun x ↦ -eps * k * Real.sin (k * x) :=
    funext fun x ↦ (hasDerivAt_cos_pert h0 eps k x).deriv
  have hd2 : deriv (deriv (fun w ↦ h0 + eps * Real.cos (k * w))) =
      fun x ↦ -eps * k ^ 2 * Real.cos (k * x) := by
    rw [hd1]; ext x; rw [(hasDerivAt_sin_pert (-eps * k) k x).deriv]; ring
  have hd3 : deriv (deriv (deriv (fun w ↦ h0 + eps * Real.cos (k * w)))) =
      fun x ↦ eps * k ^ 3 * Real.sin (k * x) := by
    rw [hd2]; ext x
    have h0' : HasDerivAt (fun w : ℝ ↦ -eps * k ^ 2 * Real.cos (k * w))
        (-(-eps * k ^ 2) * k * Real.sin (k * x)) x := by
      convert hasDerivAt_cos_pert 0 (-eps * k ^ 2) k x using 1; simp
    rw [h0'.deriv]; ring
  rw [hd3, hd1]
  have hpos_y : 0 < h0 + eps * Real.cos (k * y) := by
    have habs : |eps * Real.cos (k * y)| ≤ |eps| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg eps) (Real.abs_cos_le_one (k * y))
    linarith [neg_abs_le (eps * Real.cos (k * y))]
  have hnum :
      HasDerivAt (fun x ↦ -eps * k * Real.sin (k * x)) (-eps * k ^ 2 * Real.cos (k * y)) y := by
    convert hasDerivAt_sin_pert (-eps * k) k y using 1; ring
  have hthird : HasDerivAt (fun x ↦ eps * k ^ 3 * Real.sin (k * x))
      (eps * k ^ 4 * Real.cos (k * y)) y := by
    convert hasDerivAt_sin_pert (eps * k ^ 3) k y using 1; ring
  have htot := (((hasDerivAt_cos_pert h0 eps k y).pow 3).mul hthird).add
    (hnum.div (hasDerivAt_cos_pert h0 eps k y) hpos_y.ne')
  convert htot.deriv using 1
  dsimp only [Pi.pow_apply]; norm_num; ring

/-- Linearizing the dimensionless thin-film operator around a uniform film
thickness `h0 > 0` along a cosine perturbation `ε * cos(k * x)` yields the
dispersion factor `thinFilmDispersion h0 k * cos(k * x0)`. -/
theorem thinFilm_linearized_operator_cos {h0 : ℝ} (hh0 : 0 < h0) (k x0 : ℝ) :
    deriv (fun eps ↦ thinFilmDimensionlessRhs (fun x ↦ h0 + eps * Real.cos (k * x)) x0) 0 =
      thinFilmDispersion h0 k * Real.cos (k * x0) := by
  let c := Real.cos (k * x0)
  let s := Real.sin (k * x0)
  let phi : ℝ → ℝ := fun eps ↦
    -(3 * (h0 + eps * c) ^ 2 * (-eps * k * s) * (eps * k ^ 3 * s) +
      (h0 + eps * c) ^ 3 * (eps * k ^ 4 * c) +
      ((-eps * k ^ 2 * c) * (h0 + eps * c) - (-eps * k * s) ^ 2) / (h0 + eps * c) ^ 2)
  have hev :
      (fun eps ↦ thinFilmDimensionlessRhs (fun x ↦ h0 + eps * Real.cos (k * x)) x0) =ᶠ[nhds 0]
        phi := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hh0)] with eps heps
    rw [Metric.mem_ball, dist_zero_right] at heps
    unfold thinFilmDimensionlessRhs
    rw [deriv_cos_perturbation hh0 k eps x0 heps]
  have hlin : HasDerivAt (fun eps ↦ h0 + eps * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add h0
  have ha1 : HasDerivAt (fun eps ↦ -eps * k * s) (-k * s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const k).mul_const s
  have hb1 : HasDerivAt (fun eps ↦ eps * k ^ 3 * s) (k ^ 3 * s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k ^ 3)).mul_const s
  have ht1 : HasDerivAt
      (fun eps ↦ 3 * (h0 + eps * c) ^ 2 * (-eps * k * s) * (eps * k ^ 3 * s)) 0 0 := by
    convert (((hlin.pow 2).const_mul 3).mul ha1).mul hb1 using 1; dsimp; ring
  have hb2 : HasDerivAt (fun eps ↦ eps * k ^ 4 * c) (k ^ 4 * c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k ^ 4)).mul_const c
  have ht2 : HasDerivAt (fun eps ↦ (h0 + eps * c) ^ 3 * (eps * k ^ 4 * c))
      (h0 ^ 3 * (k ^ 4 * c)) 0 := by
    convert (hlin.pow 3).mul hb2 using 1; dsimp; ring
  have ha3 : HasDerivAt (fun eps ↦ -eps * k ^ 2 * c) (-k ^ 2 * c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (k ^ 2)).mul_const c
  have hden0 : (h0 + 0 * c) ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hh0.ne'
  have ht3 : HasDerivAt
      (fun eps ↦ ((-eps * k ^ 2 * c) * (h0 + eps * c) - (-eps * k * s) ^ 2) / (h0 + eps * c) ^ 2)
      ((-k ^ 2 * c * h0) / h0 ^ 2) 0 := by
    convert ((ha3.mul hlin).sub (ha1.pow 2)).div (hlin.pow 2) hden0 using 1
    dsimp; field_simp [hh0.ne']; ring
  rw [(((ht1.add ht2).add ht3).neg.congr_of_eventuallyEq hev).deriv]
  unfold thinFilmDispersion; dsimp only [c]; field_simp [hh0.ne']; ring

private lemma hasDerivAt_thinFilmDimensionlessRhsℂ_complex {h0 : ℝ} (hh0 : 0 < h0) (k x0 : ℝ) :
    HasDerivAt
      (fun z : ℂ ↦ thinFilmDimensionlessRhsℂ
        (fun x ↦ (h0 : ℂ) + z * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) x0)
      ((thinFilmDispersion h0 k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x0 : ℂ))) 0 := by
  let E : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  have hE : ∀ x : ℝ, HasDerivAt E (Complex.I * (k : ℂ) * E x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (k : ℂ) * (x : ℂ)) (Complex.I * (k : ℂ)) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (k : ℂ))
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (k : ℂ))) x :=
      (Complex.hasDerivAt_exp (Complex.I * (k : ℂ) * (x : ℂ))).comp x h1
    convert h2 using 1; dsimp only [E]; ring
  let phi : ℂ → ℂ := fun z ↦ -(
    3 * ((h0 : ℂ) + z * E x0) ^ 2 * (z * (Complex.I * (k : ℂ)) * E x0) *
      (z * (Complex.I * (k : ℂ)) ^ 3 * E x0) +
    ((h0 : ℂ) + z * E x0) ^ 3 * (z * (Complex.I * (k : ℂ)) ^ 4 * E x0) +
    ((z * (Complex.I * (k : ℂ)) ^ 2 * E x0) * ((h0 : ℂ) + z * E x0) -
      (z * (Complex.I * (k : ℂ)) * E x0) ^ 2) / ((h0 : ℂ) + z * E x0) ^ 2)
  have hev :
      (fun z : ℂ ↦ thinFilmDimensionlessRhsℂ (fun x ↦ (h0 : ℂ) + z * E x) x0) =ᶠ[nhds 0]
        phi := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hh0)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hd1 : deriv (fun x ↦ (h0 : ℂ) + z * E x) = fun x ↦ z * (Complex.I * (k : ℂ)) * E x := by
      ext x; rw [(((hE x).const_mul z).const_add (h0 : ℂ)).deriv]; ring
    have hd2 : deriv (deriv (fun x ↦ (h0 : ℂ) + z * E x)) =
        fun x ↦ z * (Complex.I * (k : ℂ)) ^ 2 * E x := by
      rw [hd1]; ext x; rw [((hE x).const_mul (z * (Complex.I * (k : ℂ)))).deriv]; ring
    have hd3 : deriv (deriv (deriv (fun x ↦ (h0 : ℂ) + z * E x))) =
        fun x ↦ z * (Complex.I * (k : ℂ)) ^ 3 * E x := by
      rw [hd2]; ext x; rw [((hE x).const_mul (z * (Complex.I * (k : ℂ)) ^ 2)).deriv]; ring
    have hnormE : ∀ y : ℝ, ‖E y‖ = 1 := by
      intro y
      have harg : Complex.I * (k : ℂ) * (y : ℂ) = ((k * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      dsimp only [E]; rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hne : (h0 : ℂ) + z * E x0 ≠ 0 := by
      have hsub : ‖(h0 : ℂ)‖ - ‖z * E x0‖ ≤ ‖(h0 : ℂ) + z * E x0‖ := by
        simpa using norm_sub_norm_le (h0 : ℂ) (-(z * E x0))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0, norm_mul, hnormE, mul_one] at hsub
      exact norm_pos_iff.mp (by linarith)
    unfold thinFilmDimensionlessRhsℂ
    have hbody : (fun y ↦
        ((h0 : ℂ) + z * E y) ^ 3 * deriv (deriv (deriv (fun x ↦ (h0 : ℂ) + z * E x))) y +
        deriv (fun x ↦ (h0 : ℂ) + z * E x) y / ((h0 : ℂ) + z * E y)) =
      fun y ↦
        ((h0 : ℂ) + z * E y) ^ 3 * (z * (Complex.I * (k : ℂ)) ^ 3 * E y) +
        (z * (Complex.I * (k : ℂ)) * E y) / ((h0 : ℂ) + z * E y) := by
      ext y; rw [hd3, hd1]
    rw [hbody]
    have hg := ((hE x0).const_mul z).const_add (h0 : ℂ)
    have hnum : HasDerivAt (fun y ↦ z * (Complex.I * (k : ℂ)) * E y)
        (z * (Complex.I * (k : ℂ)) ^ 2 * E x0) x0 := by
      convert (hE x0).const_mul (z * (Complex.I * (k : ℂ))) using 1; ring
    have hthird : HasDerivAt (fun y ↦ z * (Complex.I * (k : ℂ)) ^ 3 * E y)
        (z * (Complex.I * (k : ℂ)) ^ 4 * E x0) x0 := by
      convert (hE x0).const_mul (z * (Complex.I * (k : ℂ)) ^ 3) using 1; ring
    have htot := (((hg.pow 3).mul hthird).add (hnum.div hg hne)).deriv
    have htot' : deriv (fun y ↦
        ((h0 : ℂ) + z * E y) ^ 3 * (z * (Complex.I * (k : ℂ)) ^ 3 * E y) +
        (z * (Complex.I * (k : ℂ)) * E y) / ((h0 : ℂ) + z * E y)) x0 =
      ((3 : ℕ) : ℂ) * ((h0 : ℂ) + z * E x0) ^ (3 - 1) * (z * (Complex.I * (k : ℂ) * E x0)) *
        (z * (Complex.I * (k : ℂ)) ^ 3 * E x0) +
      ((h0 : ℂ) + z * E x0) ^ 3 * (z * (Complex.I * (k : ℂ)) ^ 4 * E x0) +
      ((z * (Complex.I * (k : ℂ)) ^ 2 * E x0) * ((h0 : ℂ) + z * E x0) -
        (z * (Complex.I * (k : ℂ)) * E x0) * (z * (Complex.I * (k : ℂ) * E x0))) /
        ((h0 : ℂ) + z * E x0) ^ 2 := by
      convert htot using 1
    rw [htot']; dsimp only [phi]; norm_num; ring
  have hlin : HasDerivAt (fun z : ℂ ↦ (h0 : ℂ) + z * E x0) (E x0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (E x0)).const_add (h0 : ℂ)
  have ha1 : HasDerivAt (fun z : ℂ ↦ z * (Complex.I * (k : ℂ)) * E x0)
      ((Complex.I * (k : ℂ)) * E x0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (Complex.I * (k : ℂ))).mul_const (E x0)
  have hb1 : HasDerivAt (fun z : ℂ ↦ z * (Complex.I * (k : ℂ)) ^ 3 * E x0)
      ((Complex.I * (k : ℂ)) ^ 3 * E x0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ((Complex.I * (k : ℂ)) ^ 3)).mul_const (E x0)
  have ht1 : HasDerivAt (fun z : ℂ ↦ 3 * ((h0 : ℂ) + z * E x0) ^ 2 *
      (z * (Complex.I * (k : ℂ)) * E x0) * (z * (Complex.I * (k : ℂ)) ^ 3 * E x0)) 0 0 := by
    convert (((hlin.pow 2).const_mul 3).mul ha1).mul hb1 using 1; dsimp; ring
  have hb2 : HasDerivAt (fun z : ℂ ↦ z * (Complex.I * (k : ℂ)) ^ 4 * E x0)
      ((Complex.I * (k : ℂ)) ^ 4 * E x0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ((Complex.I * (k : ℂ)) ^ 4)).mul_const (E x0)
  have ht2 : HasDerivAt (fun z : ℂ ↦ ((h0 : ℂ) + z * E x0) ^ 3 *
      (z * (Complex.I * (k : ℂ)) ^ 4 * E x0))
        ((h0 : ℂ) ^ 3 * ((Complex.I * (k : ℂ)) ^ 4 * E x0)) 0 := by
    convert (hlin.pow 3).mul hb2 using 1; dsimp; ring
  have ha3 : HasDerivAt (fun z : ℂ ↦ z * (Complex.I * (k : ℂ)) ^ 2 * E x0)
      ((Complex.I * (k : ℂ)) ^ 2 * E x0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ((Complex.I * (k : ℂ)) ^ 2)).mul_const (E x0)
  have hden0 : ((h0 : ℂ) + 0 * E x0) ^ 2 ≠ 0 := by
    simp [Complex.ofReal_eq_zero.not.mpr hh0.ne']
  have ht3 : HasDerivAt (fun z : ℂ ↦ ((z * (Complex.I * (k : ℂ)) ^ 2 * E x0) *
      ((h0 : ℂ) + z * E x0) - (z * (Complex.I * (k : ℂ)) * E x0) ^ 2) / ((h0 : ℂ) + z * E x0) ^ 2)
      (((Complex.I * (k : ℂ)) ^ 2 * E x0 * (h0 : ℂ)) / (h0 : ℂ) ^ 2) 0 := by
    convert ((ha3.mul hlin).sub (ha1.pow 2)).div (hlin.pow 2) hden0 using 1
    dsimp; field_simp [Complex.ofReal_ne_zero.mpr hh0.ne']; ring
  convert ((ht1.add ht2).add ht3).neg.congr_of_eventuallyEq hev using 1
  unfold thinFilmDispersion; push_cast
  have hI2 : (Complex.I * (k : ℂ)) ^ 2 = -(k : ℂ) ^ 2 := by
    calc (Complex.I * (k : ℂ)) ^ 2 = Complex.I ^ 2 * (k : ℂ) ^ 2 := by ring
      _ = -(k : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have hI4 : (Complex.I * (k : ℂ)) ^ 4 = (k : ℂ) ^ 4 := by
    calc (Complex.I * (k : ℂ)) ^ 4 = ((Complex.I * (k : ℂ)) ^ 2) ^ 2 := by ring
      _ = (-(k : ℂ) ^ 2) ^ 2 := by rw [hI2]
      _ = (k : ℂ) ^ 4 := by ring
  rw [hI2, hI4]
  dsimp only [E]
  rw [show Complex.I * (k : ℂ) * (x0 : ℂ) = (k : ℂ) * Complex.I * (x0 : ℂ) by ring]
  field_simp [Complex.ofReal_ne_zero.mpr hh0.ne']; ring

/-- Linearizing the complex dimensionless thin-film operator around a uniform film
thickness `h0 > 0` along the complex Fourier mode `ε * exp(i * k * x)` yields
`thinFilmDispersion h0 k * exp(i * k * x0)`. -/
theorem thinFilm_linearized_operator_exp {h0 : ℝ} (hh0 : 0 < h0) (k x0 : ℝ) :
    deriv (fun eps : ℝ ↦
      thinFilmDimensionlessRhsℂ
        (fun x ↦ (h0 : ℂ) + (eps : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
        x0) 0 =
      (thinFilmDispersion h0 k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x0 : ℂ)) :=
  (hasDerivAt_thinFilmDimensionlessRhsℂ_complex hh0 k x0).comp_ofReal.deriv

/-- For the exponential normal-mode ansatz `h(x, t) = h0 + ε * exp(i * k * x + ω * t)`
around `h0 > 0`, the linearized thin-film PDE residual `∂_t h - f(h)` at `ε = 0`
vanishes if and only if `ω` satisfies the dispersion relation `ω = -h0^3 * k^4 + k^2 / h0`. -/
theorem thinFilm_dispersion_relation_exp {h0 : ℝ} (hh0 : 0 < h0) (k : ℝ) (omega : ℂ)
    (x0 t0 : ℝ) :
    deriv (fun eps : ℝ ↦
      deriv (fun t : ℝ ↦
        (h0 : ℂ) + (eps : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x0 : ℂ) + omega * (t : ℂ))) t0 -
      thinFilmDimensionlessRhsℂ (fun x : ℝ ↦
        (h0 : ℂ) + (eps : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + omega * (t0 : ℂ))) x0) 0 = 0 ↔
      omega = thinFilmDispersion h0 k := by
  let c := Complex.exp (omega * (t0 : ℂ))
  let E0 := Complex.exp (Complex.I * (k : ℂ) * (x0 : ℂ) + omega * (t0 : ℂ))
  have ht_eq : ∀ eps : ℝ,
      deriv (fun t : ℝ ↦
        (h0 : ℂ) + (eps : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x0 : ℂ) + omega * (t : ℂ))) t0 =
        (eps : ℂ) * (omega * E0) := by
    intro eps
    have h1 : HasDerivAt
        (fun t : ℝ ↦ Complex.I * (k : ℂ) * (x0 : ℂ) + omega * (t : ℂ)) omega t0 := by
      simpa using (((hasDerivAt_id t0).ofReal_comp).const_mul omega).const_add
        (Complex.I * (k : ℂ) * (x0 : ℂ))
    have h2 : HasDerivAt
        (fun t : ℝ ↦ (h0 : ℂ) + (eps : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x0 : ℂ) + omega * (t : ℂ)))
        ((eps : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (x0 : ℂ) + omega * (t0 : ℂ)) * omega))
        t0 :=
      (((Complex.hasDerivAt_exp _).comp t0 h1).const_mul (eps : ℂ)).const_add (h0 : ℂ)
    rw [h2.deriv]; dsimp only [E0]; ring
  have hdt : HasDerivAt (fun eps : ℝ ↦
      deriv (fun t : ℝ ↦
        (h0 : ℂ) + (eps : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x0 : ℂ) + omega * (t : ℂ))) t0)
      (omega * E0) 0 := by
    simp_rw [ht_eq]
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (omega * E0)
  have hx_eq : ∀ eps : ℝ,
      thinFilmDimensionlessRhsℂ (fun x : ℝ ↦
        (h0 : ℂ) + (eps : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + omega * (t0 : ℂ))) x0 =
      thinFilmDimensionlessRhsℂ (fun x : ℝ ↦
        (h0 : ℂ) + ((eps : ℂ) * c) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) x0 := by
    intro eps; congr 1; ext x; dsimp only [c]; rw [Complex.exp_add]; ring
  have hc_deriv : HasDerivAt (fun eps : ℝ ↦ (eps : ℂ) * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const c
  have hdx : HasDerivAt (fun eps : ℝ ↦
      thinFilmDimensionlessRhsℂ (fun x : ℝ ↦
        (h0 : ℂ) + (eps : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + omega * (t0 : ℂ))) x0)
      ((thinFilmDispersion h0 k : ℂ) * E0) 0 := by
    simp_rw [hx_eq]
    let g : ℂ → ℂ := fun z ↦ thinFilmDimensionlessRhsℂ
      (fun x ↦ (h0 : ℂ) + z * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) x0
    have hfz : HasDerivAt g
        ((thinFilmDispersion h0 k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x0 : ℂ)))
        ((0 : ℝ) * c) := by
      simpa [g] using hasDerivAt_thinFilmDimensionlessRhsℂ_complex hh0 k x0
    refine (hfz.scomp (0 : ℝ) hc_deriv).congr_deriv ?_
    dsimp only [c, E0]; rw [smul_eq_mul, Complex.exp_add]; ring
  have hsub : HasDerivAt (fun eps : ℝ ↦
      deriv (fun t : ℝ ↦
        (h0 : ℂ) + (eps : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x0 : ℂ) + omega * (t : ℂ))) t0 -
      thinFilmDimensionlessRhsℂ (fun x : ℝ ↦
        (h0 : ℂ) + (eps : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + omega * (t0 : ℂ))) x0)
      (omega * E0 - (thinFilmDispersion h0 k : ℂ) * E0) 0 := hdt.sub hdx
  rw [hsub.deriv]
  have hfac : omega * E0 - (thinFilmDispersion h0 k : ℂ) * E0 =
      (omega - (thinFilmDispersion h0 k : ℂ)) * E0 := by ring
  rw [hfac, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), sub_eq_zero]

private lemma rayleigh_fourth_power_iff {h0 : ℝ} (hh0 : 0 < h0) :
    2 * h0 ^ 4 * (2 * Real.pi) ^ 2 = 1 ↔
      h0 = (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
  let r := (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr4 : r ^ 4 = (2 * (2 * Real.pi) ^ 2)⁻¹ := by
    dsimp only [r]; rw [mul_pow]
    have h1 : ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 = (2 : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2 : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 4 = (2 * Real.pi) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h1, h2, Real.rpow_neg (by norm_num), Real.rpow_one,
      Real.rpow_neg (by positivity), Real.rpow_two, mul_inv]
  constructor
  · intro h
    have hh0_4 : h0 ^ 4 = r ^ 4 := by
      rw [hr4]; have hpi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
      field_simp [hpi] at h ⊢; linarith
    have hdiff : (h0 - r) * ((h0 + r) * (h0 ^ 2 + r ^ 2)) = 0 := by linear_combination hh0_4
    have hpos_fac : 0 < (h0 + r) * (h0 ^ 2 + r ^ 2) := by positivity
    rcases mul_eq_zero.mp hdiff with hsub | hzero
    · exact sub_eq_zero.mp hsub
    · linarith
  · intro h
    subst h; rw [hr4]
    have hpi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    field_simp [hpi]

/-- For `h0 > 0`, the wavenumber `k = 2 * π` is a critical point of the dispersion
relation if and only if `h0 = 2^(-1/4) * (2 * π)^(-1/2)`. -/
theorem thinFilm_rayleigh_mode_iff {h0 : ℝ} (hh0 : 0 < h0) :
    deriv (thinFilmDispersion h0) (2 * Real.pi) = 0 ↔
      h0 = (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
  have hd : HasDerivAt (thinFilmDispersion h0)
      (-h0 ^ 3 * (4 * (2 * Real.pi) ^ 3) + (2 * (2 * Real.pi)) / h0) (2 * Real.pi) := by
    have h1 : HasDerivAt (fun k ↦ -h0 ^ 3 * k ^ 4)
        (-h0 ^ 3 * (4 * (2 * Real.pi) ^ 3)) (2 * Real.pi) := by
      simpa using ((hasDerivAt_id (2 * Real.pi)).pow 4).const_mul (-h0 ^ 3)
    have h2 : HasDerivAt (fun k ↦ k ^ 2 / h0) ((2 * (2 * Real.pi)) / h0) (2 * Real.pi) := by
      simpa using ((hasDerivAt_id (2 * Real.pi)).pow 2).div_const h0
    exact h1.add h2
  rw [hd.deriv, ← rayleigh_fourth_power_iff hh0]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h; field_simp [hh0.ne', hpi] at h; nlinarith [Real.pi_pos]
  · intro h; field_simp [hh0.ne', hpi]; nlinarith [Real.pi_pos]

/-- At the Rayleigh critical thickness `h0 = 2^(-1/4) * (2 * π)^(-1/2)`, the
dispersion relation attains its global maximum over all real wavenumbers `k`
at `k = 2 * π`. -/
theorem thinFilm_rayleigh_global_max {h0 : ℝ}
    (hh0 : h0 = (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) (k : ℝ) :
    thinFilmDispersion h0 k ≤ thinFilmDispersion h0 (2 * Real.pi) := by
  have hh0_pos : 0 < h0 := by rw [hh0]; positivity
  have hcrit : 2 * h0 ^ 4 * (2 * Real.pi) ^ 2 = 1 :=
    (rayleigh_fourth_power_iff hh0_pos).mpr hh0
  have hid : thinFilmDispersion h0 (2 * Real.pi) - thinFilmDispersion h0 k =
      h0 ^ 3 * (k ^ 2 - (2 * Real.pi) ^ 2) ^ 2 := by
    unfold thinFilmDispersion; field_simp [hh0_pos.ne']
    linear_combination (k ^ 2 - (2 * Real.pi) ^ 2) * hcrit
  have hnonneg : 0 ≤ h0 ^ 3 * (k ^ 2 - (2 * Real.pi) ^ 2) ^ 2 := by positivity
  linarith

/-- Sinusoidally perturbed initial film height `h(x, 0) = h0 + A * cos(2 * π * x)`
exciting the Rayleigh unstable mode on the unit periodic domain. -/
noncomputable def thinFilmInitialHeight (h0 A x : ℝ) : ℝ :=
  h0 + A * Real.cos (2 * Real.pi * x)

/-- The initial film height profile `h0 + A * cos(2 * π * x)` is `1`-periodic in `x`. -/
theorem thinFilmInitialHeight_periodic (h0 A x : ℝ) :
    thinFilmInitialHeight h0 A (x + 1) = thinFilmInitialHeight h0 A x := by
  unfold thinFilmInitialHeight
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- For non-negative perturbation amplitude `A ≥ 0`, the initial film height is bounded
above by its crest elevation `h0 + A`. -/
theorem thinFilmInitialHeight_le {A : ℝ} (hA : 0 ≤ A) (h0 x : ℝ) :
    thinFilmInitialHeight h0 A x ≤ h0 + A := by
  unfold thinFilmInitialHeight
  linarith [mul_le_of_le_one_right hA (Real.cos_le_one (2 * Real.pi * x))]

/-- At `x = 0`, the initial film height attains its crest value `h0 + A`. -/
theorem thinFilmInitialHeight_zero (h0 A : ℝ) :
    thinFilmInitialHeight h0 A 0 = h0 + A := by
  simp [thinFilmInitialHeight]

/-- Whenever `|A| < h0`, the initial film height remains strictly positive everywhere. -/
theorem thinFilmInitialHeight_pos {h0 A : ℝ} (hA : |A| < h0) (x : ℝ) :
    0 < thinFilmInitialHeight h0 A x := by
  unfold thinFilmInitialHeight
  have habs : |A * Real.cos (2 * Real.pi * x)| ≤ |A| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg A)
      (Real.abs_cos_le_one (2 * Real.pi * x))
  linarith [neg_abs_le (A * Real.cos (2 * Real.pi * x))]

/-! ### Second-order centered finite-difference discretization -/

/-- Second-order centered finite-difference spatial discretization of the
dimensionless thin-film evolution operator on a periodic grid `ZMod N` with
grid spacing `dx`. -/
noncomputable def thinFilmDiscreteRhs {N : ℕ} (dx : ℝ) (h : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  -h j ^ 3 * ((h (j - 2) - 4 * h (j - 1) + 6 * h j - 4 * h (j + 1) + h (j + 2)) / dx ^ 4) -
    3 * h j ^ 2 * ((h (j + 1) - h (j - 1)) / (2 * dx)) *
      ((-h (j - 2) + 2 * h (j - 1) - 2 * h (j + 1) + h (j + 2)) / (2 * dx ^ 3)) -
    (1 / h j) * ((h (j + 1) - 2 * h j + h (j - 1)) / dx ^ 2) +
    (1 / h j ^ 2) * ((h (j + 1) - h (j - 1)) / (2 * dx)) ^ 2

/-- Fourth-order capillary part
`-h_j^3 * (h_{j-2} - 4 h_{j-1} + 6 h_j - 4 h_{j+1} + h_{j+2}) / dx^4`
of the second-order centered finite-difference thin-film operator on `ZMod N`. -/
noncomputable def thinFilmDiscreteCapillaryRhs {N : ℕ} (dx : ℝ) (h : ZMod N → ℝ)
    (j : ZMod N) : ℝ :=
  -h j ^ 3 * ((h (j - 2) - 4 * h (j - 1) + 6 * h j - 4 * h (j + 1) + h (j + 2)) / dx ^ 4)

/-- Frozen-coefficient fourth-order centered finite-difference operator
`-(hBar^3 / dx^4) * (u_{j-2} - 4 u_{j-1} + 6 u_j - 4 u_{j+1} + u_{j+2})`
on a periodic grid `ZMod N`. -/
noncomputable def thinFilmFourthOrderDiscrete {N : ℕ} (dx hBar : ℝ) (u : ZMod N → ℂ)
    (j : ZMod N) : ℂ :=
  -(hBar : ℂ) ^ 3 *
    (u (j - 2) - 4 * u (j - 1) + 6 * u j - 4 * u (j + 1) + u (j + 2)) / (dx : ℂ) ^ 4

/-- Linearizing the full discrete thin-film operator `thinFilmDiscreteRhs` around a
uniform non-zero thickness `hBar ≠ 0` along a perturbation `u : ZMod N → ℝ` yields
the discrete fourth-order capillary and second-order van der Waals operators. -/
theorem thinFilmDiscreteRhs_linearized_deriv {N : ℕ} {hBar dx : ℝ}
    (hhBar : hBar ≠ 0) (hdx : dx ≠ 0) (u : ZMod N → ℝ) (j : ZMod N) :
    deriv (fun eps ↦ thinFilmDiscreteRhs dx (fun i ↦ hBar + eps * u i) j) 0 =
      -hBar ^ 3 * (u (j - 2) - 4 * u (j - 1) + 6 * u j - 4 * u (j + 1) + u (j + 2)) / dx ^ 4 -
        (1 / hBar) * (u (j + 1) - 2 * u j + u (j - 1)) / dx ^ 2 := by
  let d4 := (u (j - 2) - 4 * u (j - 1) + 6 * u j - 4 * u (j + 1) + u (j + 2)) / dx ^ 4
  let d1 := (u (j + 1) - u (j - 1)) / (2 * dx)
  let d3 := (-u (j - 2) + 2 * u (j - 1) - 2 * u (j + 1) + u (j + 2)) / (2 * dx ^ 3)
  let d2 := (u (j + 1) - 2 * u j + u (j - 1)) / dx ^ 2
  have heq : (fun eps ↦ thinFilmDiscreteRhs dx (fun i ↦ hBar + eps * u i) j) = fun eps ↦
      -(hBar + eps * u j) ^ 3 * (eps * d4) -
        3 * (hBar + eps * u j) ^ 2 * (eps * d1) * (eps * d3) -
        (1 / (hBar + eps * u j)) * (eps * d2) +
        (1 / (hBar + eps * u j) ^ 2) * (eps * d1) ^ 2 := by
    ext eps; unfold thinFilmDiscreteRhs; dsimp only [d4, d1, d3, d2]; ring
  have hh : HasDerivAt (fun eps ↦ hBar + eps * u j) (u j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u j)).const_add hBar
  have hh0 : hBar + 0 * u j ≠ 0 := by simpa using hhBar
  have hd4 : HasDerivAt (fun eps ↦ eps * d4) d4 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const d4
  have hd1 : HasDerivAt (fun eps ↦ eps * d1) d1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const d1
  have hd3 : HasDerivAt (fun eps ↦ eps * d3) d3 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const d3
  have hd2 : HasDerivAt (fun eps ↦ eps * d2) d2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const d2
  have ht1 : HasDerivAt (fun eps ↦ -(hBar + eps * u j) ^ 3 * (eps * d4)) (-hBar ^ 3 * d4) 0 := by
    convert ((hh.pow 3).neg.mul hd4) using 1; dsimp; ring
  have ht2 : HasDerivAt (fun eps ↦ 3 * (hBar + eps * u j) ^ 2 * (eps * d1) * (eps * d3)) 0 0 := by
    convert (((hh.pow 2).const_mul 3).mul hd1).mul hd3 using 1; dsimp; ring
  have ht3 : HasDerivAt (fun eps ↦ (1 / (hBar + eps * u j)) * (eps * d2)) ((1 / hBar) * d2) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hh hh0).mul hd2 using 1; dsimp; ring
  have ht4 : HasDerivAt (fun eps ↦ (1 / (hBar + eps * u j) ^ 2) * (eps * d1) ^ 2) 0 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div (hh.pow 2) (pow_ne_zero 2 hh0)).mul
      (hd1.pow 2) using 1; dsimp; ring
  rw [heq]; convert (((ht1.sub ht2).sub ht3).add ht4).deriv using 1
  dsimp only [d4, d2]; field_simp [hhBar, hdx]; ring

/-- The complexified linearization of the discrete capillary operator
`thinFilmDiscreteCapillaryRhs` around a uniform thickness `hBar` coincides with the
frozen-coefficient fourth-order operator `thinFilmFourthOrderDiscrete`. -/
theorem thinFilmDiscreteCapillary_linearized_deriv {N : ℕ} (dx hBar : ℝ) (u : ZMod N → ℝ)
    (j : ZMod N) :
    (deriv (fun eps ↦ thinFilmDiscreteCapillaryRhs dx (fun i ↦ hBar + eps * u i) j) 0 : ℂ) =
      thinFilmFourthOrderDiscrete dx hBar (fun i ↦ (u i : ℂ)) j := by
  let d4 := (u (j - 2) - 4 * u (j - 1) + 6 * u j - 4 * u (j + 1) + u (j + 2)) / dx ^ 4
  have heq : (fun eps ↦ thinFilmDiscreteCapillaryRhs dx (fun i ↦ hBar + eps * u i) j) =
      fun eps ↦ -(hBar + eps * u j) ^ 3 * (eps * d4) := by
    ext eps; unfold thinFilmDiscreteCapillaryRhs; dsimp only [d4]; ring
  have hh : HasDerivAt (fun eps ↦ hBar + eps * u j) (u j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u j)).const_add hBar
  have hd4 : HasDerivAt (fun eps ↦ eps * d4) d4 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const d4
  have hhd : HasDerivAt (fun eps ↦ thinFilmDiscreteCapillaryRhs dx (fun i ↦ hBar + eps * u i) j)
      (-hBar ^ 3 * d4) 0 := by
    rw [heq]; convert (hh.pow 3).neg.mul hd4 using 1; dsimp; ring
  rw [hhd.ofReal_comp.deriv]; dsimp only [d4]; unfold thinFilmFourthOrderDiscrete; push_cast; ring

/-- Adding a spatially constant background height `hBar` leaves the fourth-order
centered finite-difference operator invariant. -/
theorem thinFilmFourthOrderDiscrete_const_add {N : ℕ} (dx hBar : ℝ) (u : ZMod N → ℂ)
    (j : ZMod N) :
    thinFilmFourthOrderDiscrete dx hBar (fun i ↦ (hBar : ℂ) + u i) j =
      thinFilmFourthOrderDiscrete dx hBar u j := by
  simp only [thinFilmFourthOrderDiscrete]; ring

/-! ### Von Neumann stability eigenvalue and explicit cutoff -/

/-- Von Neumann amplification eigenvalue
`e(k) = 2 * (hBar^3 / dx^4) * (cos(2 * k * dAlpha) - 4 * cos(k * dAlpha) + 3)`
of the fourth-order centered finite-difference operator. -/
noncomputable def thinFilmEigenvalue (hBar dx dAlpha k : ℝ) : ℝ :=
  2 * (hBar ^ 3 / dx ^ 4) * (Real.cos (2 * k * dAlpha) - 4 * Real.cos (k * dAlpha) + 3)

private lemma zmod_add_intCast_val {N : ℕ} [NeZero N] (j : ZMod N) (m : ℤ) :
    ∃ q : ℤ, ((j + (m : ZMod N)).val : ℂ) = (j.val : ℂ) + (m : ℂ) + (N : ℂ) * (q : ℂ) := by
  have hmod : (((j + (m : ZMod N)).val : ℤ) : ZMod N) = (((j.val : ℤ) + m : ℤ) : ZMod N) := by
    simp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
  rcases hmod with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  have hq' : ((j + (m : ZMod N)).val : ℤ) = (j.val : ℤ) + m + (N : ℤ) * (-q) := by linarith
  exact_mod_cast hq'

private lemma fourier_mode_shift {N : ℕ} [NeZero N] (k m : ℤ) (j : ZMod N) :
    let dAlpha := 2 * Real.pi / (N : ℝ)
    let u : ZMod N → ℂ :=
      fun i ↦ Complex.exp (Complex.I * (k : ℂ) * (i.val : ℂ) * (dAlpha : ℂ))
    u (j + (m : ZMod N)) =
      u j * Complex.exp (Complex.I * (k : ℂ) * (m : ℂ) * (dAlpha : ℂ)) := by
  intro dAlpha u
  rcases zmod_add_intCast_val j m with ⟨q, hq⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdAlpha : (N : ℂ) * (dAlpha : ℂ) = 2 * Real.pi := by
    dsimp only [dAlpha]; push_cast; field_simp [hN]
  have hper : Complex.exp (Complex.I * (k : ℂ) * ((N : ℂ) * (q : ℂ)) * (dAlpha : ℂ)) = 1 := by
    have harg : Complex.I * (k : ℂ) * ((N : ℂ) * (q : ℂ)) * (dAlpha : ℂ) =
        ((k * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      calc Complex.I * (k : ℂ) * ((N : ℂ) * (q : ℂ)) * (dAlpha : ℂ)
            = (k : ℂ) * (q : ℂ) * (((N : ℂ) * (dAlpha : ℂ)) * Complex.I) := by ring
        _ = ((k * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by rw [hdAlpha]; push_cast; ring
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (k * q)
  dsimp only [u]; rw [hq]
  have hexp :
      Complex.I * (k : ℂ) * ((j.val : ℂ) + (m : ℂ) + (N : ℂ) * (q : ℂ)) * (dAlpha : ℂ) =
        Complex.I * (k : ℂ) * (j.val : ℂ) * (dAlpha : ℂ) +
          Complex.I * (k : ℂ) * (m : ℂ) * (dAlpha : ℂ) +
          Complex.I * (k : ℂ) * ((N : ℂ) * (q : ℂ)) * (dAlpha : ℂ) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_add, hper, mul_one]

/-- On a periodic grid `ZMod N` (`[NeZero N]`) with angular spacing
`dAlpha = 2 * π / N` and grid spacing `dx ≠ 0`, each integer Fourier mode
`u(j) = exp(i * k * j.val * dAlpha)` is an eigenfunction of
`thinFilmFourthOrderDiscrete` with eigenvalue `-thinFilmEigenvalue hBar dx dAlpha k`. -/
theorem thinFilmFourthOrderDiscrete_fourier_mode {N : ℕ} [NeZero N]
    {dx : ℝ} (hdx : dx ≠ 0) (hBar : ℝ) (k : ℤ) (j : ZMod N) :
    let dAlpha := 2 * Real.pi / (N : ℝ)
    let u : ZMod N → ℂ :=
      fun i ↦ Complex.exp (Complex.I * (k : ℂ) * (i.val : ℂ) * (dAlpha : ℂ))
    thinFilmFourthOrderDiscrete dx hBar u j =
      -(thinFilmEigenvalue hBar dx dAlpha k : ℂ) * u j := by
  intro dAlpha u
  have hshift : ∀ m : ℤ, u (j + (m : ZMod N)) =
      u j * Complex.exp ((m : ℂ) * ((k : ℂ) * (dAlpha : ℂ)) * Complex.I) := by
    intro m
    have h := fourier_mode_shift k m j
    dsimp only [u, dAlpha] at h ⊢
    rw [h]; congr 2; ring
  have hm2 : u (j - 2) = u j * Complex.exp (-(2 * ((k : ℂ) * (dAlpha : ℂ)) * Complex.I)) := by
    rw [show j - 2 = j + ((-2 : ℤ) : ZMod N) by norm_num [sub_eq_add_neg], hshift (-2)]
    congr 2; push_cast; ring
  have hm1 : u (j - 1) = u j * Complex.exp (-(((k : ℂ) * (dAlpha : ℂ)) * Complex.I)) := by
    rw [show j - 1 = j + ((-1 : ℤ) : ZMod N) by norm_num [sub_eq_add_neg], hshift (-1)]
    congr 2; push_cast; ring
  have hp1 : u (j + 1) = u j * Complex.exp (((k : ℂ) * (dAlpha : ℂ)) * Complex.I) := by
    rw [show j + 1 = j + ((1 : ℤ) : ZMod N) by norm_num, hshift 1]; congr 2; push_cast; ring
  have hp2 : u (j + 2) = u j * Complex.exp (2 * ((k : ℂ) * (dAlpha : ℂ)) * Complex.I) := by
    rw [show j + 2 = j + ((2 : ℤ) : ZMod N) by norm_num, hshift 2]; congr 2
  have hcos1 : Complex.exp (((k : ℂ) * (dAlpha : ℂ)) * Complex.I) +
      Complex.exp (-(((k : ℂ) * (dAlpha : ℂ)) * Complex.I)) =
      2 * Complex.cos ((k : ℂ) * (dAlpha : ℂ)) := by simp only [Complex.cos, neg_mul]; ring
  have hcos2 : Complex.exp (2 * ((k : ℂ) * (dAlpha : ℂ)) * Complex.I) +
      Complex.exp (-(2 * ((k : ℂ) * (dAlpha : ℂ)) * Complex.I)) =
      2 * Complex.cos (2 * (k : ℂ) * (dAlpha : ℂ)) := by
    rw [Complex.cos, neg_mul]
    have ha : 2 * ((k : ℂ) * (dAlpha : ℂ)) * Complex.I =
        2 * (k : ℂ) * (dAlpha : ℂ) * Complex.I := by ring
    rw [ha]; ring
  have hdiff : u (j - 2) - 4 * u (j - 1) + 6 * u j - 4 * u (j + 1) + u (j + 2) =
      2 * (Complex.cos (2 * (k : ℂ) * (dAlpha : ℂ)) -
        4 * Complex.cos ((k : ℂ) * (dAlpha : ℂ)) + 3) * u j := by
    rw [hm2, hm1, hp1, hp2]; linear_combination (u j) * hcos2 - (4 * u j) * hcos1
  unfold thinFilmFourthOrderDiscrete thinFilmEigenvalue
  rw [hdiff]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hdx]

private lemma cos_combination_eq_sq (theta : ℝ) :
    Real.cos (2 * theta) - 4 * Real.cos theta + 3 = 2 * (Real.cos theta - 1) ^ 2 := by
  rw [Real.cos_two_mul]; ring

private lemma cos_combination_eq_sin_pow (theta : ℝ) :
    Real.cos (2 * theta) - 4 * Real.cos theta + 3 = 8 * Real.sin (theta / 2) ^ 4 := by
  rw [cos_combination_eq_sq]
  have hcos2 : Real.cos theta = 1 - 2 * Real.sin (theta / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (theta / 2)
    rw [mul_div_cancel₀ theta (two_ne_zero' ℝ)] at h1
    linarith [Real.sin_sq_add_cos_sq (theta / 2)]
  rw [hcos2]; ring

/-- For non-negative background thickness `hBar ≥ 0` and positive grid spacing
`dx > 0`, the von Neumann eigenvalue `thinFilmEigenvalue hBar dx dAlpha k` is
non-negative for every real wavenumber `k`. -/
theorem thinFilmEigenvalue_nonneg {hBar dx : ℝ} (hhBar : 0 ≤ hBar) (hdx : 0 < dx)
    (dAlpha k : ℝ) :
    0 ≤ thinFilmEigenvalue hBar dx dAlpha k := by
  unfold thinFilmEigenvalue
  rw [show 2 * k * dAlpha = 2 * (k * dAlpha) by ring, cos_combination_eq_sq]
  positivity

/-- For `hBar ≥ 0`, `dx > 0`, and `dAlpha = 2 * π * dx`, the discrete von Neumann
eigenvalue `thinFilmEigenvalue hBar dx dAlpha k` is bounded above by its
small-wavenumber continuum asymptote `16 * π^4 * hBar^3 * k^4` for all `k : ℝ`. -/
theorem thinFilmEigenvalue_le_small_k {hBar dx : ℝ} (hhBar : 0 ≤ hBar) (hdx : 0 < dx) (k : ℝ) :
    thinFilmEigenvalue hBar dx (2 * Real.pi * dx) k ≤ 16 * Real.pi ^ 4 * hBar ^ 3 * k ^ 4 := by
  let theta := k * (2 * Real.pi * dx)
  have hsin : Real.sin (theta / 2) ^ 4 ≤ (theta / 2) ^ 4 := by
    have hpow : |Real.sin (theta / 2)| ^ 4 ≤ |theta / 2| ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 4
    have hsq1 : |Real.sin (theta / 2)| ^ 4 = Real.sin (theta / 2) ^ 4 := by
      rw [show |Real.sin (theta / 2)| ^ 4 = (|Real.sin (theta / 2)| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hsq2 : |theta / 2| ^ 4 = (theta / 2) ^ 4 := by
      rw [show |theta / 2| ^ 4 = (|theta / 2| ^ 2) ^ 2 by ring, sq_abs]; ring
    linarith
  have hcos_le : Real.cos (2 * theta) - 4 * Real.cos theta + 3 ≤ theta ^ 4 / 2 := by
    rw [cos_combination_eq_sin_pow]; linarith
  unfold thinFilmEigenvalue
  rw [show 2 * k * (2 * Real.pi * dx) = 2 * theta by dsimp only [theta]; ring]
  calc 2 * (hBar ^ 3 / dx ^ 4) * (Real.cos (2 * theta) - 4 * Real.cos theta + 3)
        ≤ 2 * (hBar ^ 3 / dx ^ 4) * (theta ^ 4 / 2) :=
          mul_le_mul_of_nonneg_left hcos_le (by positivity)
    _ = 16 * Real.pi ^ 4 * hBar ^ 3 * k ^ 4 := by
          dsimp only [theta]; field_simp [hdx.ne']; ring

/-- Canonical initial fourth-order damping coefficient `λ_0 = (32 / 3) * π^4 * hBar^3`
obtained from the `k → 0` limit of `(2 / 3) * e(k) / k^4`. -/
noncomputable def thinFilmInitialDampingCoeff (hBar : ℝ) : ℝ :=
  (32 / 3 : ℝ) * Real.pi ^ 4 * hBar ^ 3

/-- As `k → 0` (`k ≠ 0`), the normalized second-order stability threshold
`(2 / 3) * e(k) / k^4` converges to `thinFilmInitialDampingCoeff hBar`. -/
theorem tendsto_thinFilm_damping_ratio_zero (hBar : ℝ) {dx : ℝ} (hdx : 0 < dx) :
    Filter.Tendsto
      (fun k : ℝ ↦ ((2 / 3 : ℝ) * thinFilmEigenvalue hBar dx (2 * Real.pi * dx) k) / k ^ 4)
      (nhdsWithin 0 {0}ᶜ) (nhds (thinFilmInitialDampingCoeff hBar)) := by
  let c := Real.pi * dx
  have hslope : Filter.Tendsto (fun k : ℝ ↦ Real.sin (c * k) / k)
      (nhdsWithin 0 {0}ᶜ) (nhds c) := by
    have hd : HasDerivAt (fun k : ℝ ↦ Real.sin (c * k)) c 0 := by
      have h1 : HasDerivAt (fun k : ℝ ↦ c * k) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      have h2 : HasDerivAt (fun k : ℝ ↦ Real.sin (c * k)) (Real.cos (c * 0) * c) 0 :=
        (Real.hasDerivAt_sin (c * 0)).comp (0 : ℝ) h1
      convert h2 using 1; rw [mul_zero, Real.cos_zero, one_mul]
    convert hasDerivAt_iff_tendsto_slope.mp hd using 1
    ext k; simp [slope, sub_zero, div_eq_inv_mul]
  have heq : (fun k : ℝ ↦ ((2 / 3 : ℝ) * thinFilmEigenvalue hBar dx (2 * Real.pi * dx) k) / k ^ 4) =
      fun k : ℝ ↦ ((32 / 3 : ℝ) * hBar ^ 3 / dx ^ 4) * (Real.sin (c * k) / k) ^ 4 := by
    ext k; unfold thinFilmEigenvalue
    rw [show 2 * k * (2 * Real.pi * dx) = 2 * (k * (2 * Real.pi * dx)) by ring,
      cos_combination_eq_sin_pow,
      show k * (2 * Real.pi * dx) / 2 = c * k by dsimp only [c]; ring]
    ring
  rw [heq]
  convert (hslope.pow 4).const_mul ((32 / 3 : ℝ) * hBar ^ 3 / dx ^ 4) using 1
  unfold thinFilmInitialDampingCoeff; dsimp only [c]; field_simp [hdx.ne']

/-- Choosing `lam0 ≥ (32 / 3) * π^4 * hBar^3` ensures that the initial power-law
damping spectrum `lam0 * k^4` dominates the second-order stability threshold
`(2 / 3) * thinFilmEigenvalue hBar dx (2 * π * dx) k` for every wavenumber `k`. -/
theorem thinFilm_initial_damping_sufficient {hBar dx lam0 : ℝ}
    (hhBar : 0 ≤ hBar) (hdx : 0 < dx)
    (hlam0 : (32 / 3 : ℝ) * Real.pi ^ 4 * hBar ^ 3 ≤ lam0) (k : ℝ) :
    (2 / 3 : ℝ) * thinFilmEigenvalue hBar dx (2 * Real.pi * dx) k ≤ lam0 * k ^ 4 := by
  have hev := thinFilmEigenvalue_le_small_k hhBar hdx k
  calc (2 / 3 : ℝ) * thinFilmEigenvalue hBar dx (2 * Real.pi * dx) k
        ≤ (2 / 3 : ℝ) * (16 * Real.pi ^ 4 * hBar ^ 3 * k ^ 4) := by linarith
    _ = ((32 / 3 : ℝ) * Real.pi ^ 4 * hBar ^ 3) * k ^ 4 := by ring
    _ ≤ lam0 * k ^ 4 := mul_le_mul_of_nonneg_right hlam0 (by positivity)

/-- Choosing `λ_0 = thinFilmInitialDampingCoeff hBar` suffices to bound the second-order
stability threshold `(2 / 3) * e(k)` by `λ_0 * k^4` for all wavenumbers `k`. -/
theorem thinFilm_critical_damping_sufficient {hBar dx : ℝ} (hhBar : 0 ≤ hBar) (hdx : 0 < dx)
    (k : ℝ) :
    (2 / 3 : ℝ) * thinFilmEigenvalue hBar dx (2 * Real.pi * dx) k ≤
      thinFilmInitialDampingCoeff hBar * k ^ 4 :=
  thinFilm_initial_damping_sufficient hhBar hdx le_rfl k

/-- Explicit stability threshold wavenumber
`k_e = (1 / (2 * π)) * (2 / (dt * hBar^3))^(1 / 4)` below which the unstabilized
explicit scheme is linearly stable. -/
noncomputable def thinFilmExplicitCutoff (hBar dt : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (2 / (dt * hBar ^ 3)) ^ ((1 : ℝ) / 4)

/-- Small-wavenumber continuum asymptote `hBar^3 * (2 * π * k)^4` of the discrete
von Neumann eigenvalue `e(k)`. -/
noncomputable def thinFilmEigenvalueAsymptote (hBar k : ℝ) : ℝ :=
  hBar ^ 3 * (2 * Real.pi * k) ^ 4

/-- At the explicit stability cutoff `k_e = thinFilmExplicitCutoff hBar dt`, the
continuum asymptote `hBar^3 * (2 * π * k_e)^4` equals `2 / dt`. -/
theorem thinFilmEigenvalueAsymptote_cutoff_eq {hBar dt : ℝ} (hhBar : 0 < hBar) (hdt : 0 < dt) :
    thinFilmEigenvalueAsymptote hBar (thinFilmExplicitCutoff hBar dt) = 2 / dt := by
  unfold thinFilmEigenvalueAsymptote thinFilmExplicitCutoff
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel hpi, one_mul,
    ← Real.rpow_natCast ((2 / (dt * hBar ^ 3)) ^ ((1 : ℝ) / 4)),
    ← Real.rpow_mul (by positivity)]
  norm_num; field_simp [hhBar.ne', hdt.ne']

/-- For `hBar > 0`, `dt > 0`, `dx > 0`, and `0 ≤ k < thinFilmExplicitCutoff hBar dt`,
the von Neumann eigenvalue satisfies `thinFilmEigenvalue hBar dx (2 * π * dx) k < 2 / dt`. -/
theorem thinFilmEigenvalue_lt_explicit_cutoff {hBar dt dx k : ℝ}
    (hhBar : 0 < hBar) (hdt : 0 < dt) (hdx : 0 < dx)
    (hk0 : 0 ≤ k) (hk : k < thinFilmExplicitCutoff hBar dt) :
    thinFilmEigenvalue hBar dx (2 * Real.pi * dx) k < 2 / dt := by
  have hev := thinFilmEigenvalue_le_small_k hhBar.le hdx k
  have hk4 : k ^ 4 < thinFilmExplicitCutoff hBar dt ^ 4 :=
    pow_lt_pow_left₀ hk hk0 (by norm_num)
  have hcut4 : 16 * Real.pi ^ 4 * hBar ^ 3 * thinFilmExplicitCutoff hBar dt ^ 4 = 2 / dt := by
    have h := thinFilmEigenvalueAsymptote_cutoff_eq hhBar hdt
    unfold thinFilmEigenvalueAsymptote at h
    linarith [show hBar ^ 3 * (2 * Real.pi * thinFilmExplicitCutoff hBar dt) ^ 4 =
      16 * Real.pi ^ 4 * hBar ^ 3 * thinFilmExplicitCutoff hBar dt ^ 4 by ring]
  calc thinFilmEigenvalue hBar dx (2 * Real.pi * dx) k
        ≤ 16 * Real.pi ^ 4 * hBar ^ 3 * k ^ 4 := hev
    _ < 16 * Real.pi ^ 4 * hBar ^ 3 * thinFilmExplicitCutoff hBar dt ^ 4 :=
          mul_lt_mul_of_pos_left hk4 (by positivity)
    _ = 2 / dt := hcut4

/-- Every non-negative integer Fourier mode index `k : ℕ` strictly below the explicit
stability cutoff `thinFilmExplicitCutoff hBar dt` satisfies `e(k) < 2 / dt`. -/
theorem thinFilmEigenvalue_nat_lt_explicit_cutoff {hBar dt dx : ℝ}
    (hhBar : 0 < hBar) (hdt : 0 < dt) (hdx : 0 < dx)
    (k : ℕ) (hk : (k : ℝ) < thinFilmExplicitCutoff hBar dt) :
    thinFilmEigenvalue hBar dx (2 * Real.pi * dx) (k : ℝ) < 2 / dt :=
  thinFilmEigenvalue_lt_explicit_cutoff hhBar hdt hdx (Nat.cast_nonneg k) hk

end Papers.arxiv_2207_10646

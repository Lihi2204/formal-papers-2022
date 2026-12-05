module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2211_00084.StaggeredDiscretization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Discrete Fourier Multipliers and Scaled Symbol Matrices

Formalization of the Courant number, fourth- and eighth-order staggered and collocated discrete
Fourier multipliers, all five scaled spatial symbol matrices $\Delta t \boldsymbol{H}$ with their
similarity transformations, skew-Hermitian normality, characteristic polynomials, and exact
spectra (`nyquist4_2sd_lt_1sd`, `nyquist8_2sd_lt_1sd`), plus compiling counterexamples
(`centered8HLiteralAppA4_pi_ne`) for the literal typographical formulas in `arXiv:2211.00084`,
proved under standard Lean axioms.

## Source correspondence
* `manuscript_Faber_polynomials.tex`:
  Section 5.1 (`\label{eq_alpha}`, ll. 783–819) and Appendix A.4
  (`\label{sec_appendix_stability_dispersion}`, items 1–3 and multiplier tables, ll. 1483–1550).

## Formalization Notes
* Appendix A.4 (ll. 1527–1530, 1537–1544): outer exponential shifts in $g_{11}, g_{12}, g_{21},
  g_{22}$ omit $i$ (whereas Section 5.1 ll. 806–807 includes $i$).
* Appendix A.4 (l. 1530): 4th-order $g_{22}$ writes $k_x \Delta x$ in place of $k_y \Delta x$.
* Appendix A.4 (ll. 1545–1548): 8th-order $h_{11}, h_{22}$ omit $i$ in $e^{\pm m k \Delta x}$.
-/

public section
noncomputable section
open scoped Matrix

namespace Papers.arxiv_2211_00084

open Complex (I)

/-! ### 1. Courant Number and Discrete Fourier Multipliers -/

section Multipliers

/-- Dimensionless Courant–Friedrichs–Lewy number `α = c * dt / dx`. -/
def cflAlpha (c dt dx : ℝ) : ℝ := c * dt / dx
theorem cflAlpha_def (c dt dx : ℝ) : cflAlpha c dt dx = c * dt / dx := by rfl
@[simp, grind =] theorem cflAlpha_apply (c dt dx : ℝ) : cflAlpha c dt dx = c * dt / dx := by rfl

private theorem ofReal_re_eq (z : ℂ) : (z.re : ℂ) = z - I * (z.im : ℂ) := by
  linear_combination Complex.re_add_im z
private theorem cexp_add_one (k dx x : ℂ) :
    Complex.exp (I * k * (x + dx)) = Complex.exp (I * (k * dx)) * Complex.exp (I * k * x) := by
  rw [← Complex.exp_add]; congr 1; ring
private theorem cexp_sub_one (k dx x : ℂ) :
    Complex.exp (I * k * (x - dx)) = Complex.exp (-I * (k * dx)) * Complex.exp (I * k * x) := by
  rw [← Complex.exp_add]; congr 1; ring

private theorem mul_exp_neg_half_sin (a : ℝ) (ep eq : ℂ) (θ : ℝ)
    (hp : -I * (θ : ℂ) / 2 + I * ↑(a * θ / 2) = ep)
    (hq : -I * (θ : ℂ) / 2 + -I * ↑(a * θ / 2) = eq) :
    I * Complex.exp (-I * (θ : ℂ) / 2) * (Real.sin (a * θ / 2) : ℂ) =
      (Complex.exp ep - Complex.exp eq) / 2 := by
  have hs : I * (Real.sin (a * θ / 2) : ℂ) =
      (Complex.exp (I * ↑(a * θ / 2)) - Complex.exp (-I * ↑(a * θ / 2))) / 2 := by
    rw [Complex.ofReal_sin, Complex.sin, show -↑(a * θ / 2) * I = -I * ↑(a * θ / 2) by ring,
      show ↑(a * θ / 2) * I = I * ↑(a * θ / 2) by ring]; ring_nf; simp only [Complex.I_sq]; ring
  have h1 : Complex.exp (-I * ↑θ / 2) * Complex.exp (I * ↑(a * θ / 2)) = Complex.exp ep := by
    rw [← Complex.exp_add, hp]
  have h2 : Complex.exp (-I * ↑θ / 2) * Complex.exp (-I * ↑(a * θ / 2)) = Complex.exp eq := by
    rw [← Complex.exp_add, hq]
  linear_combination Complex.exp (-I * (θ : ℂ) / 2) * hs + (h1 - h2) / 2

private theorem star_amp_phase (θ amp : ℝ) :
    star (I * Complex.exp (-I * (θ : ℂ) / 2) * (amp : ℂ)) =
      -(I * Complex.exp (I * (θ : ℂ) / 2) * (amp : ℂ)) := by
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj,
    map_div₀, map_neg, map_ofNat]
  ring

private theorem mul_amp_phase (θ amp : ℝ) :
    (I * Complex.exp (-I * (θ : ℂ) / 2) * (amp : ℂ)) *
      (I * Complex.exp (I * (θ : ℂ) / 2) * (amp : ℂ)) = -((amp : ℂ) ^ 2) := by
  have hexp : Complex.exp (I * (θ : ℂ) / 2) * Complex.exp (-I * (θ : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add, show I * (θ : ℂ) / 2 + -I * (θ : ℂ) / 2 = 0 by ring, Complex.exp_zero]
  calc _ = I ^ 2 * (Complex.exp (I * ↑θ / 2) * Complex.exp (-I * ↑θ / 2)) * (amp : ℂ) ^ 2 := by ring
    _ = -((amp : ℂ) ^ 2) := by rw [Complex.I_sq, hexp]; ring

private theorem ccos_eq_exp (z : ℂ) :
    Complex.cos z = (Complex.exp (-I * z) + Complex.exp (I * z)) / 2 := by
  rw [Complex.cos, show -z * I = -I * z by ring, show z * I = I * z by ring]; ring

private theorem cos_eq_one_sub_two_sin_sq (θ : ℝ) : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  have h1 := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h1
  linarith

private theorem star_eq_neg_symm {a b : ℂ} (h : star a = -b) : star b = -a := by
  have h' := congrArg star h; rw [star_star, star_neg] at h'; linear_combination h'

private theorem sin_half_pow_bounds (θ : ℝ) (k : ℕ) :
    -1 ≤ Real.sin (θ / 2) ^ k ∧ Real.sin (θ / 2) ^ k ≤ 1 :=
  abs_le.mp (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))

/-- Adjoint fourth-order staggered Fourier multiplier at normalized wavenumber `θ = k * dx`. -/
def staggered4G11 (θ : ℝ) : ℂ := (1 / 24 : ℂ) *
  (27 * (1 - Complex.exp (-I * ↑θ)) + Complex.exp (-2 * I * ↑θ) - Complex.exp (I * ↑θ))
theorem staggered4G11_def (θ : ℝ) : staggered4G11 θ = (1 / 24 : ℂ) *
    (27 * (1 - Complex.exp (-I * ↑θ)) + Complex.exp (-2 * I * ↑θ) - Complex.exp (I * ↑θ)) := by rfl
/-- Forward fourth-order staggered Fourier multiplier at normalized wavenumber `θ = k * dx`. -/
def staggered4G21 (θ : ℝ) : ℂ := (1 / 24 : ℂ) *
  (27 * (Complex.exp (I * ↑θ) - 1) + Complex.exp (-I * ↑θ) - Complex.exp (2 * I * ↑θ))
theorem staggered4G21_def (θ : ℝ) : staggered4G21 θ = (1 / 24 : ℂ) *
    (27 * (Complex.exp (I * ↑θ) - 1) + Complex.exp (-I * ↑θ) - Complex.exp (2 * I * ↑θ)) := by rfl
/-- Real symbol amplitude `(27 sin(θ/2) - sin(3θ/2)) / 12` of the 4th-order staggered stencil. -/
def staggered4Amp (θ : ℝ) : ℝ := (27 * Real.sin (θ / 2) - Real.sin (3 * θ / 2)) / 12
theorem staggered4Amp_def (θ : ℝ) :
    staggered4Amp θ = (27 * Real.sin (θ / 2) - Real.sin (3 * θ / 2)) / 12 := by rfl
@[simp, grind =] theorem staggered4G11_zero : staggered4G11 0 = 0 := by simp [staggered4G11_def]
@[simp, grind =] theorem staggered4G21_zero : staggered4G21 0 = 0 := by simp [staggered4G21_def]
@[simp, grind =] theorem staggered4Amp_zero : staggered4Amp 0 = 0 := by simp [staggered4Amp_def]

/-- Action of `staggeredDiff4` on a complex plane wave `exp (i k x)`. -/
theorem staggeredDiff4_planeWave {dx : ℝ} (hdx : dx ≠ 0) (k x : ℝ) :
    (staggeredDiff4 dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).re) x : ℂ) +
      I * (staggeredDiff4 dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).im) x : ℂ) =
      (staggered4G21 (k * dx) / ↑dx) * Complex.exp (I * ↑k * ↑x) := by
  rw [staggeredDiff4_def, staggeredDiff4_def, staggered4G21_def]; push_cast
  simp only [ofReal_re_eq, cexp_add_one, cexp_sub_one]
  field_simp [Complex.ofReal_ne_zero.mpr hdx]; ring

/-- Action of `staggeredDiff4Adj` on a complex plane wave `exp (i k x)`. -/
theorem staggeredDiff4Adj_planeWave {dx : ℝ} (hdx : dx ≠ 0) (k x : ℝ) :
    (staggeredDiff4Adj dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).re) x : ℂ) +
      I * (staggeredDiff4Adj dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).im) x : ℂ) =
      (staggered4G11 (k * dx) / ↑dx) * Complex.exp (I * ↑k * ↑x) := by
  rw [staggeredDiff4Adj_def, staggeredDiff4Adj_def, staggered4G11_def]; push_cast
  simp only [ofReal_re_eq, cexp_add_one, cexp_sub_one]
  field_simp [Complex.ofReal_ne_zero.mpr hdx]; ring

/-- Polar-amplitude factorization of `staggered4G11 θ`. -/
theorem staggered4G11_eq_amp (θ : ℝ) :
    staggered4G11 θ = I * Complex.exp (-I * ↑θ / 2) * ↑(staggered4Amp θ) := by
  have h1 := mul_exp_neg_half_sin 1 0 (-I * ↑θ) θ (by push_cast; ring) (by push_cast; ring)
  have h3 := mul_exp_neg_half_sin 3 (I * ↑θ) (-2 * I * ↑θ) θ
    (by push_cast; ring) (by push_cast; ring)
  rw [one_mul, Complex.exp_zero] at h1; rw [staggered4G11_def, staggered4Amp_def]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -(9 / 4 : ℂ) * h1 + (1 / 12 : ℂ) * h3

@[simp, grind =] theorem star_staggered4G11 (θ : ℝ) :
    star (staggered4G11 θ) = -staggered4G21 θ := by
  rw [staggered4G11_def, staggered4G21_def]
  simp only [Complex.star_def, map_mul, map_add, map_sub, map_div₀, map_one, map_ofNat,
    ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring_nf
@[simp, grind =] theorem star_staggered4G21 (θ : ℝ) :
    star (staggered4G21 θ) = -staggered4G11 θ := star_eq_neg_symm (star_staggered4G11 θ)
/-- Polar-amplitude factorization of `staggered4G21 θ`. -/
theorem staggered4G21_eq_amp (θ : ℝ) :
    staggered4G21 θ = I * Complex.exp (I * ↑θ / 2) * ↑(staggered4Amp θ) := by
  have h := star_staggered4G11 θ; rw [staggered4G11_eq_amp, star_amp_phase] at h
  exact neg_inj.mp h.symm
@[simp, grind =] theorem staggered4G11_mul_staggered4G21 (θ : ℝ) :
    staggered4G11 θ * staggered4G21 θ = -((staggered4Amp θ : ℂ) ^ 2) := by
  rw [staggered4G11_eq_amp, staggered4G21_eq_amp, mul_amp_phase]
/-- Polynomial-in-`sin (θ / 2)` expansion of `staggered4Amp θ`. -/
theorem staggered4Amp_eq_sin (θ : ℝ) :
    staggered4Amp θ = 2 * Real.sin (θ / 2) + (1 / 3) * Real.sin (θ / 2) ^ 3 := by
  rw [staggered4Amp_def, show 3 * θ / 2 = 3 * (θ / 2) by ring, Real.sin_three_mul]; ring
/-- Global amplitude bound `|staggered4Amp θ| ≤ 7 / 3`. -/
theorem abs_staggered4Amp_le (θ : ℝ) : |staggered4Amp θ| ≤ 7 / 3 := by
  rw [staggered4Amp_eq_sin, abs_le]
  constructor <;> linarith [sin_half_pow_bounds θ 1, sin_half_pow_bounds θ 3]
@[simp, grind =] theorem staggered4Amp_pi : staggered4Amp Real.pi = 7 / 3 := by
  rw [staggered4Amp_eq_sin, Real.sin_pi_div_two]; norm_num
/-- Evaluation `staggered4G11 π = 7 / 3` at the Nyquist wavenumber. -/
theorem staggered4G11_pi : staggered4G11 Real.pi = 7 / 3 := by
  rw [staggered4G11_eq_amp, staggered4Amp_pi,
    show -I * (Real.pi : ℂ) / 2 = (-(Real.pi / 2) : ℝ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
/-- Evaluation `staggered4G21 π = -7 / 3` at the Nyquist wavenumber. -/
theorem staggered4G21_pi : staggered4G21 Real.pi = -(7 / 3 : ℂ) := by
  have h := star_staggered4G11 Real.pi; rw [staggered4G11_pi] at h
  exact neg_inj.mp (by simpa using h.symm)

/-- Adjoint eighth-order staggered Fourier multiplier at normalized wavenumber `θ = k * dx`. -/
def staggered8G11 (θ : ℝ) : ℂ := (1225 / 1024 : ℂ) * (1 - Complex.exp (-I * ↑θ) +
  (1 / 15 : ℂ) * (Complex.exp (-2 * I * ↑θ) - Complex.exp (I * ↑θ)) +
  (1 / 125 : ℂ) * (Complex.exp (2 * I * ↑θ) - Complex.exp (-3 * I * ↑θ)) +
  (1 / 1715 : ℂ) * (Complex.exp (-4 * I * ↑θ) - Complex.exp (3 * I * ↑θ)))
theorem staggered8G11_def (θ : ℝ) : staggered8G11 θ = (1225 / 1024 : ℂ) *
    (1 - Complex.exp (-I * ↑θ) + (1 / 15 : ℂ) * (Complex.exp (-2 * I * ↑θ) - Complex.exp (I * ↑θ)) +
      (1 / 125 : ℂ) * (Complex.exp (2 * I * ↑θ) - Complex.exp (-3 * I * ↑θ)) +
      (1 / 1715 : ℂ) * (Complex.exp (-4 * I * ↑θ) - Complex.exp (3 * I * ↑θ))) := by rfl
/-- Forward eighth-order staggered Fourier multiplier at normalized wavenumber `θ = k * dx`. -/
def staggered8G21 (θ : ℝ) : ℂ := (1225 / 1024 : ℂ) * (Complex.exp (I * ↑θ) - 1 +
  (1 / 15 : ℂ) * (Complex.exp (-I * ↑θ) - Complex.exp (2 * I * ↑θ)) +
  (1 / 125 : ℂ) * (Complex.exp (3 * I * ↑θ) - Complex.exp (-2 * I * ↑θ)) +
  (1 / 1715 : ℂ) * (Complex.exp (-3 * I * ↑θ) - Complex.exp (4 * I * ↑θ)))
theorem staggered8G21_def (θ : ℝ) : staggered8G21 θ = (1225 / 1024 : ℂ) *
    (Complex.exp (I * ↑θ) - 1 + (1 / 15 : ℂ) * (Complex.exp (-I * ↑θ) - Complex.exp (2 * I * ↑θ)) +
      (1 / 125 : ℂ) * (Complex.exp (3 * I * ↑θ) - Complex.exp (-2 * I * ↑θ)) +
      (1 / 1715 : ℂ) * (Complex.exp (-3 * I * ↑θ) - Complex.exp (4 * I * ↑θ))) := by rfl
/-- Real trigonometric amplitude of the eighth-order staggered first-derivative stencil. -/
def staggered8Amp (θ : ℝ) : ℝ := (1225 / 512) * (Real.sin (θ / 2) -
  Real.sin (3 * θ / 2) / 15 + Real.sin (5 * θ / 2) / 125 - Real.sin (7 * θ / 2) / 1715)
theorem staggered8Amp_def (θ : ℝ) : staggered8Amp θ = (1225 / 512) * (Real.sin (θ / 2) -
    Real.sin (3 * θ / 2) / 15 + Real.sin (5 * θ / 2) / 125 -
    Real.sin (7 * θ / 2) / 1715) := by rfl
@[simp, grind =] theorem staggered8G11_zero : staggered8G11 0 = 0 := by simp [staggered8G11_def]
@[simp, grind =] theorem staggered8G21_zero : staggered8G21 0 = 0 := by simp [staggered8G21_def]
@[simp, grind =] theorem staggered8Amp_zero : staggered8Amp 0 = 0 := by simp [staggered8Amp_def]

/-- Action of `staggeredDiff8` on a complex plane wave `exp (i k x)`. -/
theorem staggeredDiff8_planeWave {dx : ℝ} (hdx : dx ≠ 0) (k x : ℝ) :
    (staggeredDiff8 dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).re) x : ℂ) +
      I * (staggeredDiff8 dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).im) x : ℂ) =
      (staggered8G21 (k * dx) / ↑dx) * Complex.exp (I * ↑k * ↑x) := by
  rw [staggeredDiff8_def, staggeredDiff8_def, staggered8G21_def]; push_cast
  simp only [ofReal_re_eq, cexp_add_one, cexp_sub_one]
  field_simp [Complex.ofReal_ne_zero.mpr hdx]; ring

/-- Action of `staggeredDiff8Adj` on a complex plane wave `exp (i k x)`. -/
theorem staggeredDiff8Adj_planeWave {dx : ℝ} (hdx : dx ≠ 0) (k x : ℝ) :
    (staggeredDiff8Adj dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).re) x : ℂ) +
      I * (staggeredDiff8Adj dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).im) x : ℂ) =
      (staggered8G11 (k * dx) / ↑dx) * Complex.exp (I * ↑k * ↑x) := by
  rw [staggeredDiff8Adj_def, staggeredDiff8Adj_def, staggered8G11_def]; push_cast
  simp only [ofReal_re_eq, cexp_add_one, cexp_sub_one]
  field_simp [Complex.ofReal_ne_zero.mpr hdx]; ring

/-- Polar-amplitude factorization of `staggered8G11 θ`. -/
theorem staggered8G11_eq_amp (θ : ℝ) :
    staggered8G11 θ = I * Complex.exp (-I * ↑θ / 2) * ↑(staggered8Amp θ) := by
  have h1 := mul_exp_neg_half_sin 1 0 (-I * ↑θ) θ (by push_cast; ring) (by push_cast; ring)
  have h3 := mul_exp_neg_half_sin 3 (I * ↑θ) (-2 * I * ↑θ) θ
    (by push_cast; ring) (by push_cast; ring)
  have h5 := mul_exp_neg_half_sin 5 (2 * I * ↑θ) (-3 * I * ↑θ) θ
    (by push_cast; ring) (by push_cast; ring)
  have h7 := mul_exp_neg_half_sin 7 (3 * I * ↑θ) (-4 * I * ↑θ) θ
    (by push_cast; ring) (by push_cast; ring)
  rw [one_mul, Complex.exp_zero] at h1; rw [staggered8G11_def, staggered8Amp_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  linear_combination -(1225 / 512 : ℂ) * (h1 - h3 / 15 + h5 / 125 - h7 / 1715)

@[simp, grind =] theorem star_staggered8G11 (θ : ℝ) :
    star (staggered8G11 θ) = -staggered8G21 θ := by
  rw [staggered8G11_def, staggered8G21_def]
  simp only [Complex.star_def, map_mul, map_add, map_sub, map_div₀, map_one, map_ofNat,
    ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring_nf
@[simp, grind =] theorem star_staggered8G21 (θ : ℝ) :
    star (staggered8G21 θ) = -staggered8G11 θ := star_eq_neg_symm (star_staggered8G11 θ)
/-- Polar-amplitude factorization of `staggered8G21 θ`. -/
theorem staggered8G21_eq_amp (θ : ℝ) :
    staggered8G21 θ = I * Complex.exp (I * ↑θ / 2) * ↑(staggered8Amp θ) := by
  have h := star_staggered8G11 θ; rw [staggered8G11_eq_amp, star_amp_phase] at h
  exact neg_inj.mp h.symm
@[simp, grind =] theorem staggered8G11_mul_staggered8G21 (θ : ℝ) :
    staggered8G11 θ * staggered8G21 θ = -((staggered8Amp θ : ℂ) ^ 2) := by
  rw [staggered8G11_eq_amp, staggered8G21_eq_amp, mul_amp_phase]

/-- Polynomial-in-`sin (θ / 2)` expansion of `staggered8Amp θ`. -/
theorem staggered8Amp_eq_sin (θ : ℝ) : staggered8Amp θ = 2 * Real.sin (θ / 2) +
    (1 / 3) * Real.sin (θ / 2) ^ 3 + (3 / 20) * Real.sin (θ / 2) ^ 5 +
    (5 / 56) * Real.sin (θ / 2) ^ 7 := by
  rw [staggered8Amp_def]; set φ := θ / 2
  have hcheb (a : ℝ) : Real.sin (a + 2 * φ) =
      2 * Real.sin a * (1 - 2 * Real.sin φ ^ 2) - Real.sin (a - 2 * φ) := by
    linear_combination Real.sin_add a (2 * φ) + Real.sin_sub a (2 * φ) +
      2 * Real.sin a * (Real.cos_two_mul' φ + Real.cos_sq' φ)
  have h5 := hcheb (3 * φ); have h7 := hcheb (5 * φ)
  rw [show 3 * φ + 2 * φ = 5 * φ by ring, show 3 * φ - 2 * φ = φ by ring] at h5
  rw [show 5 * φ + 2 * φ = 7 * φ by ring, show 5 * φ - 2 * φ = 3 * φ by ring, h5] at h7
  rw [show 3 * θ / 2 = 3 * φ by ring, show 5 * θ / 2 = 5 * φ by ring,
    show 7 * θ / 2 = 7 * φ by ring, h7, h5, Real.sin_three_mul]; ring

/-- Global amplitude bound `|staggered8Amp θ| ≤ 2161 / 840`. -/
theorem abs_staggered8Amp_le (θ : ℝ) : |staggered8Amp θ| ≤ 2161 / 840 := by
  rw [staggered8Amp_eq_sin, abs_le]; constructor <;>
    linarith [sin_half_pow_bounds θ 1, sin_half_pow_bounds θ 3,
      sin_half_pow_bounds θ 5, sin_half_pow_bounds θ 7]
@[simp, grind =] theorem staggered8Amp_pi : staggered8Amp Real.pi = 2161 / 840 := by
  rw [staggered8Amp_eq_sin, Real.sin_pi_div_two]; norm_num

/-- Fourth-order collocated second-derivative Fourier multiplier at `θ = k * dx`. -/
def centered4H (θ : ℝ) : ℝ := -(1 / 6) * Real.cos (2 * θ) + (8 / 3) * Real.cos θ - 5 / 2
theorem centered4H_def (θ : ℝ) :
    centered4H θ = -(1 / 6) * Real.cos (2 * θ) + (8 / 3) * Real.cos θ - 5 / 2 := by rfl
/-- Eighth-order collocated second-derivative Fourier multiplier at `θ = k * dx`. -/
def centered8H (θ : ℝ) : ℝ := -(1 / 280) * Real.cos (4 * θ) + (16 / 315) * Real.cos (3 * θ) -
  (2 / 5) * Real.cos (2 * θ) + (16 / 5) * Real.cos θ - 205 / 72
theorem centered8H_def (θ : ℝ) : centered8H θ = -(1 / 280) * Real.cos (4 * θ) +
    (16 / 315) * Real.cos (3 * θ) - (2 / 5) * Real.cos (2 * θ) +
    (16 / 5) * Real.cos θ - 205 / 72 := by rfl
@[simp, grind =] theorem centered4H_zero : centered4H 0 = 0 := by
  rw [centered4H_def]; simp; norm_num
@[simp, grind =] theorem centered8H_zero : centered8H 0 = 0 := by
  rw [centered8H_def]; simp; norm_num

/-- Complex-exponential expansion of `centered8H θ` with imaginary phase factors `± m i θ`. -/
theorem centered8H_eq_cexp (θ : ℝ) : (centered8H θ : ℂ) =
    -(1 / 560 : ℂ) * (Complex.exp (-4 * I * ↑θ) + Complex.exp (4 * I * ↑θ)) +
      (8 / 315 : ℂ) * (Complex.exp (-3 * I * ↑θ) + Complex.exp (3 * I * ↑θ)) -
      (1 / 5 : ℂ) * (Complex.exp (-2 * I * ↑θ) + Complex.exp (2 * I * ↑θ)) +
      (8 / 5 : ℂ) * (Complex.exp (-I * ↑θ) + Complex.exp (I * ↑θ)) - (205 / 72 : ℂ) := by
  rw [centered8H_def]; push_cast
  simp only [ccos_eq_exp, show -I * (4 * (θ : ℂ)) = -4 * I * ↑θ by ring,
    show I * (4 * (θ : ℂ)) = 4 * I * ↑θ by ring, show -I * (3 * (θ : ℂ)) = -3 * I * ↑θ by ring,
    show I * (3 * (θ : ℂ)) = 3 * I * ↑θ by ring, show -I * (2 * (θ : ℂ)) = -2 * I * ↑θ by ring,
    show I * (2 * (θ : ℂ)) = 2 * I * ↑θ by ring]; ring

/-- Action of `centeredSecondDiff4` on a complex plane wave `exp (i k x)`. -/
theorem centeredSecondDiff4_planeWave {dx : ℝ} (hdx : dx ≠ 0) (k x : ℝ) :
    (centeredSecondDiff4 dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).re) x : ℂ) +
      I * (centeredSecondDiff4 dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).im) x : ℂ) =
      (↑(centered4H (k * dx)) / (dx : ℂ) ^ 2) * Complex.exp (I * ↑k * ↑x) := by
  rw [centeredSecondDiff4_eq_stencil, centeredSecondDiff4_eq_stencil, centered4H_def]; push_cast
  simp only [ofReal_re_eq, cexp_add_one, cexp_sub_one, ccos_eq_exp,
    show -I * (2 * ((k : ℂ) * ↑dx)) = -2 * I * (↑k * ↑dx) by ring,
    show I * (2 * ((k : ℂ) * ↑dx)) = 2 * I * (↑k * ↑dx) by ring]
  field_simp [Complex.ofReal_ne_zero.mpr hdx]; ring

/-- Action of `centeredSecondDiff8` on a complex plane wave `exp (i k x)`. -/
theorem centeredSecondDiff8_planeWave {dx : ℝ} (hdx : dx ≠ 0) (k x : ℝ) :
    (centeredSecondDiff8 dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).re) x : ℂ) +
      I * (centeredSecondDiff8 dx (fun y ↦ (Complex.exp (I * ↑k * ↑y)).im) x : ℂ) =
      (↑(centered8H (k * dx)) / (dx : ℂ) ^ 2) * Complex.exp (I * ↑k * ↑x) := by
  rw [centeredSecondDiff8_eq_stencil, centeredSecondDiff8_eq_stencil,
    centered8H_eq_cexp]; push_cast
  simp only [ofReal_re_eq, cexp_add_one, cexp_sub_one]
  field_simp [Complex.ofReal_ne_zero.mpr hdx]; ring

/-- Polynomial-in-`sin (θ / 2)` expansion of `centered4H θ`. -/
theorem centered4H_eq_sin (θ : ℝ) :
    centered4H θ = -4 * Real.sin (θ / 2) ^ 2 - (4 / 3) * Real.sin (θ / 2) ^ 4 := by
  rw [centered4H_def, Real.cos_two_mul, cos_eq_one_sub_two_sin_sq θ]; ring
/-- Polynomial-in-`sin (θ / 2)` expansion of `centered8H θ`. -/
theorem centered8H_eq_sin (θ : ℝ) :
    centered8H θ = -4 * Real.sin (θ / 2) ^ 2 - (4 / 3) * Real.sin (θ / 2) ^ 4 -
      (32 / 45) * Real.sin (θ / 2) ^ 6 - (16 / 35) * Real.sin (θ / 2) ^ 8 := by
  rw [centered8H_def, show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul (2 * θ),
    Real.cos_three_mul θ, Real.cos_two_mul θ, cos_eq_one_sub_two_sin_sq θ]; ring
/-- Global nonpositivity `centered4H θ ≤ 0`. -/
theorem centered4H_nonpos (θ : ℝ) : centered4H θ ≤ 0 := by
  rw [centered4H_eq_sin]
  linarith [sq_nonneg (Real.sin (θ / 2)), show 0 ≤ Real.sin (θ / 2) ^ 4 by positivity]
/-- Global lower bound `-16 / 3 ≤ centered4H θ`. -/
theorem centered4H_ge (θ : ℝ) : -16 / 3 ≤ centered4H θ := by
  rw [centered4H_eq_sin]; linarith [(sin_half_pow_bounds θ 2).2, (sin_half_pow_bounds θ 4).2]
@[simp, grind =] theorem centered4H_pi : centered4H Real.pi = -16 / 3 := by
  rw [centered4H_eq_sin, Real.sin_pi_div_two]; norm_num
/-- Global nonpositivity `centered8H θ ≤ 0`. -/
theorem centered8H_nonpos (θ : ℝ) : centered8H θ ≤ 0 := by
  rw [centered8H_eq_sin]
  linarith [sq_nonneg (Real.sin (θ / 2)), show 0 ≤ Real.sin (θ / 2) ^ 4 by positivity,
    show 0 ≤ Real.sin (θ / 2) ^ 6 by positivity, show 0 ≤ Real.sin (θ / 2) ^ 8 by positivity]
/-- Global lower bound `-2048 / 315 ≤ centered8H θ`. -/
theorem centered8H_ge (θ : ℝ) : -2048 / 315 ≤ centered8H θ := by
  rw [centered8H_eq_sin]; linarith [(sin_half_pow_bounds θ 2).2, (sin_half_pow_bounds θ 4).2,
    (sin_half_pow_bounds θ 6).2, (sin_half_pow_bounds θ 8).2]
@[simp, grind =] theorem centered8H_pi : centered8H Real.pi = -2048 / 315 := by
  rw [centered8H_eq_sin, Real.sin_pi_div_two]; norm_num
/-- Nyquist spectral radius comparison `√(16 / 3) < 7 / 3` between 4th-order 2SD and 1SD. -/
theorem nyquist4_2sd_lt_1sd : Real.sqrt (16 / 3) < 7 / 3 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
/-- Nyquist spectral radius comparison `√(2048 / 315) < 2161 / 840` (8th-order 2SD vs. 1SD). -/
theorem nyquist8_2sd_lt_1sd : Real.sqrt (2048 / 315) < 2161 / 840 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

end Multipliers

/-! ### 2. Scaled Fourier Symbol Matrices, Similarity, Normality, and Spectra -/

section SymbolMatrices

private theorem inv_diagonal_fin2 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  apply Matrix.inv_eq_right_inv; rw [Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb]

private theorem isStarNormal_of_conjTranspose_eq_neg {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : Mᴴ = -M) : IsStarNormal M := by
  classical
  exact ⟨by rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose, hM, neg_mul, mul_neg]⟩

private theorem quad_imag_eq_zero_iff (a b : ℝ) (z : ℂ) :
    z ^ 2 - (a : ℂ) ^ 2 * -((b : ℂ) ^ 2) = 0 ↔
      z = I * ↑(a * b) ∨ z = -(I * ↑(a * b)) := by
  have hfac : z ^ 2 - (a : ℂ) ^ 2 * -((b : ℂ) ^ 2) =
      (z - I * ↑(a * b)) * (z - -(I * ↑(a * b))) := by
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Dimensionless scaled symbol `α • [[0, g11], [g21, 0]]` for 1D 1SD acoustics. -/
def symbol1D1SD (α : ℝ) (g11 g21 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (α : ℂ) • Matrix.of ![![0, g11], ![g21, 0]]
theorem symbol1D1SD_def (α : ℝ) (g11 g21 : ℂ) :
    symbol1D1SD α g11 g21 = (α : ℂ) • Matrix.of ![![0, g11], ![g21, 0]] := by rfl
@[simp, grind =] theorem symbol1D1SD_apply (α : ℝ) (g11 g21 : ℂ) (i j : Fin 2) :
    symbol1D1SD α g11 g21 i j = (α : ℂ) * ![![0, g11], ![g21, 0]] i j := by rfl

/-- Physical-variable 1D 1SD symbol `[[0, c^2 dt / dx * g11], [dt / dx * g21, 0]]`. -/
def symbol1D1SDPhys (c dt dx : ℝ) (g11 g21 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, ↑(c ^ 2 * dt / dx) * g11], ![↑(dt / dx) * g21, 0]]
theorem symbol1D1SDPhys_def (c dt dx : ℝ) (g11 g21 : ℂ) : symbol1D1SDPhys c dt dx g11 g21 =
    Matrix.of ![![0, ↑(c ^ 2 * dt / dx) * g11], ![↑(dt / dx) * g21, 0]] := by rfl
@[simp, grind =] theorem symbol1D1SDPhys_apply (c dt dx : ℝ) (g11 g21 : ℂ) (i j : Fin 2) :
    symbol1D1SDPhys c dt dx g11 g21 i j =
      ![![0, ↑(c ^ 2 * dt / dx) * g11], ![↑(dt / dx) * g21, 0]] i j := by rfl

/-- Similarity conjugation reducing `symbol1D1SDPhys` to `symbol1D1SD (cflAlpha c dt dx)`. -/
theorem symbol1D1SDPhys_similar {c : ℝ} (hc : c ≠ 0) (dt dx : ℝ) (g11 g21 : ℂ) :
    (Matrix.diagonal ![(c : ℂ), 1])⁻¹ * symbol1D1SDPhys c dt dx g11 g21 *
      Matrix.diagonal ![(c : ℂ), 1] = symbol1D1SD (cflAlpha c dt dx) g11 g21 := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [inv_diagonal_fin2 hcC one_ne_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hcC]

/-- Skew-Hermitian symmetry `(symbol1D1SD α g11 g21)ᴴ = -symbol1D1SD α g11 g21`
when `star g11 = -g21`. -/
theorem conjTranspose_symbol1D1SD (α : ℝ) {g11 g21 : ℂ} (hg : star g11 = -g21) :
    (symbol1D1SD α g11 g21)ᴴ = -symbol1D1SD α g11 g21 := by
  have hg' := star_eq_neg_symm hg
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hg, hg']
/-- Normality of `symbol1D1SD α g11 g21` when `star g11 = -g21`. -/
theorem isStarNormal_symbol1D1SD (α : ℝ) {g11 g21 : ℂ} (hg : star g11 = -g21) :
    IsStarNormal (symbol1D1SD α g11 g21) :=
  isStarNormal_of_conjTranspose_eq_neg (conjTranspose_symbol1D1SD α hg)
/-- Normality instance for the 4th-order staggered 1D 1SD symbol matrix. -/
instance isStarNormal_symbol1D1SD_staggered4 (α θ : ℝ) :
    IsStarNormal (symbol1D1SD α (staggered4G11 θ) (staggered4G21 θ)) :=
  isStarNormal_symbol1D1SD α (star_staggered4G11 θ)
/-- Normality instance for the 8th-order staggered 1D 1SD symbol matrix. -/
instance isStarNormal_symbol1D1SD_staggered8 (α θ : ℝ) :
    IsStarNormal (symbol1D1SD α (staggered8G11 θ) (staggered8G21 θ)) :=
  isStarNormal_symbol1D1SD α (star_staggered8G11 θ)
/-- Characteristic polynomial `det (z I - symbol1D1SD α g11 g21) = z^2 - α^2 g11 g21`. -/
theorem det_sub_symbol1D1SD (α : ℝ) (g11 g21 z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - symbol1D1SD α g11 g21) =
      z ^ 2 - (α : ℂ) ^ 2 * g11 * g21 := by
  rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, symbol1D1SD_apply]; norm_num [Fin.isValue]; ring
theorem mem_spectrum_symbol1D1SD_iff (α : ℝ) {g11 g21 : ℂ} {σ : ℝ}
    (hg : g11 * g21 = -((σ : ℂ) ^ 2)) (z : ℂ) :
    z ∈ spectrum ℂ (symbol1D1SD α g11 g21) ↔ z = I * ↑(α * σ) ∨ z = -(I * ↑(α * σ)) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_sub_symbol1D1SD, mul_assoc, hg, quad_imag_eq_zero_iff]
/-- Exact imaginary spectrum `{± i α σ}` of `symbol1D1SD α g11 g21` when `g11 * g21 = -σ^2`. -/
theorem spectrum_symbol1D1SD (α : ℝ) {g11 g21 : ℂ} {σ : ℝ} (hg : g11 * g21 = -((σ : ℂ) ^ 2)) :
    spectrum ℂ (symbol1D1SD α g11 g21) = {I * ↑(α * σ), -(I * ↑(α * σ))} := by
  ext z; simp [mem_spectrum_symbol1D1SD_iff α hg]

/-- Dimensionless scaled symbol `α • [[0, 1], [h11, 0]]` for 1D 2SD acoustics. -/
def symbol1D2SD (α h11 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (α : ℂ) • Matrix.of ![![0, 1], ![(h11 : ℂ), 0]]
theorem symbol1D2SD_def (α h11 : ℝ) :
    symbol1D2SD α h11 = (α : ℂ) • Matrix.of ![![0, 1], ![(h11 : ℂ), 0]] := by rfl
@[simp, grind =] theorem symbol1D2SD_apply (α h11 : ℝ) (i j : Fin 2) :
    symbol1D2SD α h11 i j = (α : ℂ) * ![![0, 1], ![(h11 : ℂ), 0]] i j := by rfl
/-- Physical `(u, v)` 1D 2SD symbol `[[0, dt], [c^2 dt / dx^2 * h11, 0]]`. -/
def symbol1D2SDPhys (c dt dx h11 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, (dt : ℂ)], ![↑(c ^ 2 * dt / dx ^ 2 * h11), 0]]
theorem symbol1D2SDPhys_def (c dt dx h11 : ℝ) : symbol1D2SDPhys c dt dx h11 =
    Matrix.of ![![0, (dt : ℂ)], ![↑(c ^ 2 * dt / dx ^ 2 * h11), 0]] := by rfl
@[simp, grind =] theorem symbol1D2SDPhys_apply (c dt dx h11 : ℝ) (i j : Fin 2) :
    symbol1D2SDPhys c dt dx h11 i j =
      ![![0, (dt : ℂ)], ![↑(c ^ 2 * dt / dx ^ 2 * h11), 0]] i j := by rfl

/-- Similarity conjugation reducing `symbol1D2SDPhys` to `symbol1D2SD (cflAlpha c dt dx) h11`. -/
theorem symbol1D2SDPhys_similar {c dx : ℝ} (hc : c ≠ 0) (hdx : dx ≠ 0) (dt h11 : ℝ) :
    (Matrix.diagonal ![↑(dx / c), (1 : ℂ)])⁻¹ * symbol1D2SDPhys c dt dx h11 *
      Matrix.diagonal ![↑(dx / c), (1 : ℂ)] = symbol1D2SD (cflAlpha c dt dx) h11 := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hdxC : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
  rw [inv_diagonal_fin2 (Complex.ofReal_ne_zero.mpr (div_ne_zero hdx hc)) one_ne_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hcC, hdxC]

/-- Characteristic polynomial `det (z I - symbol1D2SD α h11) = z^2 - α^2 h11`. -/
theorem det_sub_symbol1D2SD (α h11 : ℝ) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - symbol1D2SD α h11) =
      z ^ 2 - (α : ℂ) ^ 2 * (h11 : ℂ) := by
  rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, symbol1D2SD_apply]; norm_num [Fin.isValue]; ring
theorem mem_spectrum_symbol1D2SD_iff (α : ℝ) {h11 : ℝ} (hh : h11 ≤ 0) (z : ℂ) :
    z ∈ spectrum ℂ (symbol1D2SD α h11) ↔
      z = I * ↑(α * Real.sqrt (-h11)) ∨ z = -(I * ↑(α * Real.sqrt (-h11))) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_sub_symbol1D2SD,
    show (h11 : ℂ) = -((Real.sqrt (-h11) : ℂ) ^ 2) by
      norm_cast; linarith [Real.sq_sqrt (neg_nonneg.mpr hh)], quad_imag_eq_zero_iff]
/-- Exact imaginary spectrum `{± i α √(-h11)}` of `symbol1D2SD α h11` when `h11 ≤ 0`. -/
theorem spectrum_symbol1D2SD (α : ℝ) {h11 : ℝ} (hh : h11 ≤ 0) :
    spectrum ℂ (symbol1D2SD α h11) =
      {I * ↑(α * Real.sqrt (-h11)), -(I * ↑(α * Real.sqrt (-h11)))} := by
  ext z; simp [mem_spectrum_symbol1D2SD_iff α hh]

/-- Dimensionless scaled `3 × 3` Fourier symbol matrix for 2D 1SD acoustics. -/
def symbol2D1SD (α : ℝ) (g11 g12 g21 g22 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (α : ℂ) • Matrix.of ![![0, g11, g12], ![g21, 0, 0], ![g22, 0, 0]]
theorem symbol2D1SD_def (α : ℝ) (g11 g12 g21 g22 : ℂ) : symbol2D1SD α g11 g12 g21 g22 =
    (α : ℂ) • Matrix.of ![![0, g11, g12], ![g21, 0, 0], ![g22, 0, 0]] := by rfl
@[simp, grind =] theorem symbol2D1SD_apply (α : ℝ) (g11 g12 g21 g22 : ℂ) (i j : Fin 3) :
    symbol2D1SD α g11 g12 g21 g22 i j =
      (α : ℂ) * ![![0, g11, g12], ![g21, 0, 0], ![g22, 0, 0]] i j := by rfl

/-- Skew-Hermitian symmetry of `symbol2D1SD` under `star g11 = -g21` and `star g12 = -g22`. -/
theorem conjTranspose_symbol2D1SD (α : ℝ) {g11 g12 g21 g22 : ℂ}
    (hgx : star g11 = -g21) (hgy : star g12 = -g22) :
    (symbol2D1SD α g11 g12 g21 g22)ᴴ = -symbol2D1SD α g11 g12 g21 g22 := by
  have hgx' := star_eq_neg_symm hgx; have hgy' := star_eq_neg_symm hgy
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, hgx, hgy, hgx', hgy']
/-- Normality of `symbol2D1SD` under `star g11 = -g21` and `star g12 = -g22`. -/
theorem isStarNormal_symbol2D1SD (α : ℝ) {g11 g12 g21 g22 : ℂ}
    (hgx : star g11 = -g21) (hgy : star g12 = -g22) :
    IsStarNormal (symbol2D1SD α g11 g12 g21 g22) :=
  isStarNormal_of_conjTranspose_eq_neg (conjTranspose_symbol2D1SD α hgx hgy)
/-- Normality instance for the 4th-order staggered 2D 1SD symbol matrix. -/
instance isStarNormal_symbol2D1SD_staggered4 (α θx θy : ℝ) :
    IsStarNormal (symbol2D1SD α (staggered4G11 θx) (staggered4G11 θy)
      (staggered4G21 θx) (staggered4G21 θy)) :=
  isStarNormal_symbol2D1SD α (star_staggered4G11 θx) (star_staggered4G11 θy)
/-- Normality instance for the 8th-order staggered 2D 1SD symbol matrix. -/
instance isStarNormal_symbol2D1SD_staggered8 (α θx θy : ℝ) :
    IsStarNormal (symbol2D1SD α (staggered8G11 θx) (staggered8G11 θy)
      (staggered8G21 θx) (staggered8G21 θy)) :=
  isStarNormal_symbol2D1SD α (star_staggered8G11 θx) (star_staggered8G11 θy)
/-- Characteristic polynomial `z (z^2 - α^2 (g11 g21 + g12 g22))` of `symbol2D1SD`. -/
theorem det_sub_symbol2D1SD (α : ℝ) (g11 g12 g21 g22 z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - symbol2D1SD α g11 g12 g21 g22) =
      z * (z ^ 2 - (α : ℂ) ^ 2 * (g11 * g21 + g12 * g22)) := by
  rw [Matrix.det_fin_three]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, symbol2D1SD_apply]; norm_num [Fin.isValue]; ring
theorem mem_spectrum_symbol2D1SD_iff (α : ℝ) {g11 g12 g21 g22 : ℂ} {σx σy : ℝ}
    (hgx : g11 * g21 = -((σx : ℂ) ^ 2)) (hgy : g12 * g22 = -((σy : ℂ) ^ 2)) (z : ℂ) :
    z ∈ spectrum ℂ (symbol2D1SD α g11 g12 g21 g22) ↔
      z = 0 ∨ z = I * ↑(α * Real.sqrt (σx ^ 2 + σy ^ 2)) ∨
        z = -(I * ↑(α * Real.sqrt (σx ^ 2 + σy ^ 2))) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_sub_symbol2D1SD, hgx, hgy]
  have hr : (σx : ℂ) ^ 2 + (σy : ℂ) ^ 2 = (Real.sqrt (σx ^ 2 + σy ^ 2) : ℂ) ^ 2 := by
    norm_cast; exact (Real.sq_sqrt (by positivity)).symm
  rw [show -((σx : ℂ) ^ 2) + -((σy : ℂ) ^ 2) = -((Real.sqrt (σx ^ 2 + σy ^ 2) : ℂ) ^ 2) by
    linear_combination -hr, mul_eq_zero, quad_imag_eq_zero_iff]
/-- Exact spectrum `{0, ± i α √(σx^2 + σy^2)}` of `symbol2D1SD`. -/
theorem spectrum_symbol2D1SD (α : ℝ) {g11 g12 g21 g22 : ℂ} {σx σy : ℝ}
    (hgx : g11 * g21 = -((σx : ℂ) ^ 2)) (hgy : g12 * g22 = -((σy : ℂ) ^ 2)) :
    spectrum ℂ (symbol2D1SD α g11 g12 g21 g22) =
      {0, I * ↑(α * Real.sqrt (σx ^ 2 + σy ^ 2)), -(I * ↑(α * Real.sqrt (σx ^ 2 + σy ^ 2)))} := by
  ext z; simp [mem_spectrum_symbol2D1SD_iff α hgx hgy]

/-- Dimensionless scaled `2 × 2` symbol `α • [[0, 1], [h11 + h22, 0]]` for 2D 2SD acoustics. -/
def symbol2D2SD (α h11 h22 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (α : ℂ) • Matrix.of ![![0, 1], ![((h11 + h22 : ℝ) : ℂ), 0]]
theorem symbol2D2SD_def (α h11 h22 : ℝ) :
    symbol2D2SD α h11 h22 = (α : ℂ) • Matrix.of ![![0, 1], ![((h11 + h22 : ℝ) : ℂ), 0]] := by rfl
@[simp, grind =] theorem symbol2D2SD_apply (α h11 h22 : ℝ) (i j : Fin 2) :
    symbol2D2SD α h11 h22 i j = (α : ℂ) * ![![0, 1], ![((h11 + h22 : ℝ) : ℂ), 0]] i j := by rfl
/-- Reduction `symbol2D2SD α h11 h22 = symbol1D2SD α (h11 + h22)`. -/
theorem symbol2D2SD_eq_symbol1D2SD (α h11 h22 : ℝ) :
    symbol2D2SD α h11 h22 = symbol1D2SD α (h11 + h22) := by rfl
/-- Characteristic polynomial `z^2 - α^2 (h11 + h22)` of `symbol2D2SD`. -/
theorem det_sub_symbol2D2SD (α h11 h22 : ℝ) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - symbol2D2SD α h11 h22) =
      z ^ 2 - (α : ℂ) ^ 2 * ↑(h11 + h22) := by
  rw [symbol2D2SD_eq_symbol1D2SD]; exact det_sub_symbol1D2SD α (h11 + h22) z
/-- Exact imaginary spectrum `{± i α √(-(h11 + h22))}` of `symbol2D2SD` when `h11, h22 ≤ 0`. -/
theorem spectrum_symbol2D2SD (α : ℝ) {h11 h22 : ℝ} (hh1 : h11 ≤ 0) (hh2 : h22 ≤ 0) :
    spectrum ℂ (symbol2D2SD α h11 h22) =
      {I * ↑(α * Real.sqrt (-(h11 + h22))), -(I * ↑(α * Real.sqrt (-(h11 + h22))))} := by
  rw [symbol2D2SD_eq_symbol1D2SD]; exact spectrum_symbol1D2SD α (add_nonpos hh1 hh2)

/-- Factored `5 × 5` Fourier symbol matrix for decoupled 2D velocity-stress elastodynamics. -/
def symbol2DElastic (dt dx ρ μ lam : ℝ) (g11 g12 g21 g22 : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  (↑((dt / dx) * ((2 * μ + lam) / ρ)) : ℂ) • Matrix.of
    ![![0, 0, ↑(1 / (2 * μ + lam)) * g11, ↑(1 / (2 * μ + lam)) * g12, 0],
      ![0, 0, 0, ↑(1 / (2 * μ + lam)) * g21, ↑(1 / (2 * μ + lam)) * g22],
      ![↑ρ * g21, ↑(ρ * lam / (2 * μ + lam)) * g12, 0, 0, 0],
      ![↑(ρ * μ / (2 * μ + lam)) * g22, ↑(ρ * μ / (2 * μ + lam)) * g11, 0, 0, 0],
      ![↑(ρ * lam / (2 * μ + lam)) * g21, ↑ρ * g12, 0, 0, 0]]
theorem symbol2DElastic_def (dt dx ρ μ lam : ℝ) (g11 g12 g21 g22 : ℂ) :
    symbol2DElastic dt dx ρ μ lam g11 g12 g21 g22 =
      (↑((dt / dx) * ((2 * μ + lam) / ρ)) : ℂ) • Matrix.of
        ![![0, 0, ↑(1 / (2 * μ + lam)) * g11, ↑(1 / (2 * μ + lam)) * g12, 0],
          ![0, 0, 0, ↑(1 / (2 * μ + lam)) * g21, ↑(1 / (2 * μ + lam)) * g22],
          ![↑ρ * g21, ↑(ρ * lam / (2 * μ + lam)) * g12, 0, 0, 0],
          ![↑(ρ * μ / (2 * μ + lam)) * g22, ↑(ρ * μ / (2 * μ + lam)) * g11, 0, 0, 0],
          ![↑(ρ * lam / (2 * μ + lam)) * g21, ↑ρ * g12, 0, 0, 0]] := by rfl
@[simp, grind =] theorem symbol2DElastic_apply (dt dx ρ μ lam : ℝ) (g11 g12 g21 g22 : ℂ)
    (i j : Fin 5) : symbol2DElastic dt dx ρ μ lam g11 g12 g21 g22 i j =
      (↑((dt / dx) * ((2 * μ + lam) / ρ)) : ℂ) *
        ![![0, 0, ↑(1 / (2 * μ + lam)) * g11, ↑(1 / (2 * μ + lam)) * g12, 0],
          ![0, 0, 0, ↑(1 / (2 * μ + lam)) * g21, ↑(1 / (2 * μ + lam)) * g22],
          ![↑ρ * g21, ↑(ρ * lam / (2 * μ + lam)) * g12, 0, 0, 0],
          ![↑(ρ * μ / (2 * μ + lam)) * g22, ↑(ρ * μ / (2 * μ + lam)) * g11, 0, 0, 0],
          ![↑(ρ * lam / (2 * μ + lam)) * g21, ↑ρ * g12, 0, 0, 0]] i j := by rfl

/-- Unfactored `5 × 5` Fourier symbol matrix for decoupled 2D velocity-stress elastodynamics. -/
def symbol2DElasticUnfactored (dt dx ρ μ lam : ℝ) (g11 g12 g21 g22 : ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ := (↑(dt / dx) : ℂ) • Matrix.of
  ![![0, 0, ↑(1 / ρ) * g11, ↑(1 / ρ) * g12, 0], ![0, 0, 0, ↑(1 / ρ) * g21, ↑(1 / ρ) * g22],
    ![↑(2 * μ + lam) * g21, ↑lam * g12, 0, 0, 0], ![↑μ * g22, ↑μ * g11, 0, 0, 0],
    ![↑lam * g21, ↑(2 * μ + lam) * g12, 0, 0, 0]]
theorem symbol2DElasticUnfactored_def (dt dx ρ μ lam : ℝ) (g11 g12 g21 g22 : ℂ) :
    symbol2DElasticUnfactored dt dx ρ μ lam g11 g12 g21 g22 = (↑(dt / dx) : ℂ) • Matrix.of
      ![![0, 0, ↑(1 / ρ) * g11, ↑(1 / ρ) * g12, 0], ![0, 0, 0, ↑(1 / ρ) * g21, ↑(1 / ρ) * g22],
        ![↑(2 * μ + lam) * g21, ↑lam * g12, 0, 0, 0], ![↑μ * g22, ↑μ * g11, 0, 0, 0],
        ![↑lam * g21, ↑(2 * μ + lam) * g12, 0, 0, 0]] := by rfl
@[simp, grind =] theorem symbol2DElasticUnfactored_apply (dt dx ρ μ lam : ℝ)
    (g11 g12 g21 g22 : ℂ) (i j : Fin 5) :
    symbol2DElasticUnfactored dt dx ρ μ lam g11 g12 g21 g22 i j = (↑(dt / dx) : ℂ) *
      ![![0, 0, ↑(1 / ρ) * g11, ↑(1 / ρ) * g12, 0], ![0, 0, 0, ↑(1 / ρ) * g21, ↑(1 / ρ) * g22],
        ![↑(2 * μ + lam) * g21, ↑lam * g12, 0, 0, 0], ![↑μ * g22, ↑μ * g11, 0, 0, 0],
        ![↑lam * g21, ↑(2 * μ + lam) * g12, 0, 0, 0]] i j := by rfl

/-- Equality of factored and unfactored 2D elastic symbols when `ρ ≠ 0` and `2 * μ + lam ≠ 0`. -/
theorem symbol2DElastic_eq_unfactored (dt dx : ℝ) {ρ μ lam : ℝ}
    (hρ : ρ ≠ 0) (h2mulam : 2 * μ + lam ≠ 0) (g11 g12 g21 g22 : ℂ) :
    symbol2DElastic dt dx ρ μ lam g11 g12 g21 g22 =
      symbol2DElasticUnfactored dt dx ρ μ lam g11 g12 g21 g22 := by
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hMC : 2 * (μ : ℂ) + (lam : ℂ) ≠ 0 := by exact_mod_cast h2mulam
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [symbol2DElastic_apply, symbol2DElasticUnfactored_apply] <;>
    norm_num [Fin.isValue] <;> field_simp [hρC, hMC]

/-- Factored P- and S-wave characteristic polynomial of `symbol2DElasticUnfactored`. -/
theorem det_sub_symbol2DElasticUnfactored (dt dx ρ μ lam : ℝ) (g11 g12 g21 g22 z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
        symbol2DElasticUnfactored dt dx ρ μ lam g11 g12 g21 g22) =
      z * (z ^ 2 - (↑(dt / dx) : ℂ) ^ 2 * ↑((2 * μ + lam) / ρ) * (g11 * g21 + g12 * g22)) *
        (z ^ 2 - (↑(dt / dx) : ℂ) ^ 2 * ↑(μ / ρ) * (g11 * g21 + g12 * g22)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Matrix.det_fin_four, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, symbol2DElasticUnfactored_apply]
  norm_num [Fin.isValue, Fin.succAbove]; ring

/-- Factored P- and S-wave characteristic polynomial of `symbol2DElastic`. -/
theorem det_sub_symbol2DElastic (dt dx : ℝ) {ρ μ lam : ℝ}
    (hρ : ρ ≠ 0) (h2mulam : 2 * μ + lam ≠ 0) (g11 g12 g21 g22 z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
        symbol2DElastic dt dx ρ μ lam g11 g12 g21 g22) =
      z * (z ^ 2 - (↑(dt / dx) : ℂ) ^ 2 * ↑((2 * μ + lam) / ρ) * (g11 * g21 + g12 * g22)) *
        (z ^ 2 - (↑(dt / dx) : ℂ) ^ 2 * ↑(μ / ρ) * (g11 * g21 + g12 * g22)) := by
  rw [symbol2DElastic_eq_unfactored dt dx hρ h2mulam, det_sub_symbol2DElasticUnfactored]

/-- Exact P- and S-wave imaginary spectrum of `symbol2DElasticUnfactored`. -/
theorem spectrum_symbol2DElasticUnfactored (dt dx : ℝ) {ρ μ lam : ℝ}
    (hρ : 0 < ρ) (hμ : 0 ≤ μ) (h2mulam0 : 0 ≤ 2 * μ + lam) {g11 g12 g21 g22 : ℂ} {σx σy : ℝ}
    (hgx : g11 * g21 = -((σx : ℂ) ^ 2)) (hgy : g12 * g22 = -((σy : ℂ) ^ 2)) :
    spectrum ℂ (symbol2DElasticUnfactored dt dx ρ μ lam g11 g12 g21 g22) =
      {0, I * ↑((dt / dx) * Real.sqrt ((2 * μ + lam) / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2)),
        -(I * ↑((dt / dx) * Real.sqrt ((2 * μ + lam) / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2))),
        I * ↑((dt / dx) * Real.sqrt (μ / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2)),
        -(I * ↑((dt / dx) * Real.sqrt (μ / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2)))} := by
  set cp := Real.sqrt ((2 * μ + lam) / ρ); set cs := Real.sqrt (μ / ρ)
  set r := Real.sqrt (σx ^ 2 + σy ^ 2)
  have hcp : (↑((2 * μ + lam) / ρ) : ℂ) = (cp : ℂ) ^ 2 := by
    norm_cast; exact (Real.sq_sqrt (div_nonneg h2mulam0 hρ.le)).symm
  have hcs : (↑(μ / ρ) : ℂ) = (cs : ℂ) ^ 2 := by
    norm_cast; exact (Real.sq_sqrt (div_nonneg hμ hρ.le)).symm
  have hr : (σx : ℂ) ^ 2 + (σy : ℂ) ^ 2 = (r : ℂ) ^ 2 := by
    norm_cast; exact (Real.sq_sqrt (by positivity)).symm
  have hsum : g11 * g21 + g12 * g22 = -((r : ℂ) ^ 2) := by rw [hgx, hgy]; linear_combination -hr
  ext z; rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_sub_symbol2DElasticUnfactored, hsum, hcp, hcs,
    show (↑(dt / dx) : ℂ) ^ 2 * (cp : ℂ) ^ 2 * -((r : ℂ) ^ 2) =
      (↑((dt / dx) * cp) : ℂ) ^ 2 * -((r : ℂ) ^ 2) by push_cast; ring,
    show (↑(dt / dx) : ℂ) ^ 2 * (cs : ℂ) ^ 2 * -((r : ℂ) ^ 2) =
      (↑((dt / dx) * cs) : ℂ) ^ 2 * -((r : ℂ) ^ 2) by push_cast; ring,
    mul_eq_zero, mul_eq_zero, quad_imag_eq_zero_iff, quad_imag_eq_zero_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Exact P- and S-wave imaginary spectrum of `symbol2DElastic`. -/
theorem spectrum_symbol2DElastic (dt dx : ℝ) {ρ μ lam : ℝ}
    (hρ : 0 < ρ) (hμ : 0 ≤ μ) (h2mulam0 : 0 ≤ 2 * μ + lam) (h2mulam : 2 * μ + lam ≠ 0)
    {g11 g12 g21 g22 : ℂ} {σx σy : ℝ}
    (hgx : g11 * g21 = -((σx : ℂ) ^ 2)) (hgy : g12 * g22 = -((σy : ℂ) ^ 2)) :
    spectrum ℂ (symbol2DElastic dt dx ρ μ lam g11 g12 g21 g22) =
      {0, I * ↑((dt / dx) * Real.sqrt ((2 * μ + lam) / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2)),
        -(I * ↑((dt / dx) * Real.sqrt ((2 * μ + lam) / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2))),
        I * ↑((dt / dx) * Real.sqrt (μ / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2)),
        -(I * ↑((dt / dx) * Real.sqrt (μ / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2)))} := by
  rw [symbol2DElastic_eq_unfactored dt dx hρ.ne' h2mulam,
    spectrum_symbol2DElasticUnfactored dt dx hρ hμ h2mulam0 hgx hgy]

end SymbolMatrices

/-! ### 3. Literal Typographical Multiplier Formulas and Counterexamples -/

section LiteralErrataCounterexamples

/-- Literal fourth-order adjoint multiplier omitting `I` in `exp(-2θ) - exp(θ)`. -/
def staggered4G11LiteralAppA4 (θ : ℝ) : ℂ :=
  (1 / 24 : ℂ) * (27 * (1 - Complex.exp (-I * ↑θ)) + Complex.exp (-2 * ↑θ) - Complex.exp ↑θ)
theorem staggered4G11LiteralAppA4_def (θ : ℝ) : staggered4G11LiteralAppA4 θ =
    (1 / 24 : ℂ) * (27 * (1 - Complex.exp (-I * ↑θ)) +
      Complex.exp (-2 * ↑θ) - Complex.exp ↑θ) := by rfl
/-- Literal fourth-order forward multiplier omitting `I` in `exp(-θ) - exp(2θ)`. -/
def staggered4G21LiteralAppA4 (θ : ℝ) : ℂ :=
  (1 / 24 : ℂ) * (27 * (Complex.exp (I * ↑θ) - 1) + Complex.exp (-↑θ) - Complex.exp (2 * ↑θ))
theorem staggered4G21LiteralAppA4_def (θ : ℝ) : staggered4G21LiteralAppA4 θ =
    (1 / 24 : ℂ) * (27 * (Complex.exp (I * ↑θ) - 1) +
      Complex.exp (-↑θ) - Complex.exp (2 * ↑θ)) := by rfl
/-- Literal vertical forward multiplier substituting `θx` for `θy` and omitting `I`. -/
def staggered4G22LiteralAppA4 (θx _θy : ℝ) : ℂ := staggered4G21LiteralAppA4 θx
theorem staggered4G22LiteralAppA4_def (θx θy : ℝ) : staggered4G22LiteralAppA4 θx θy =
    (1 / 24 : ℂ) * (27 * (Complex.exp (I * ↑θx) - 1) +
      Complex.exp (-↑θx) - Complex.exp (2 * ↑θx)) := by rfl
/-- Literal eighth-order collocated second-derivative multiplier omitting `I` in `exp(± m θ)`. -/
def centered8HLiteralAppA4 (θ : ℝ) : ℝ := -(1 / 560) * (Real.exp (-4 * θ) + Real.exp (4 * θ)) +
  (8 / 315) * (Real.exp (-3 * θ) + Real.exp (3 * θ)) -
  (1 / 5) * (Real.exp (-2 * θ) + Real.exp (2 * θ)) +
  (8 / 5) * (Real.exp (-θ) + Real.exp θ) - 205 / 72
theorem centered8HLiteralAppA4_def (θ : ℝ) : centered8HLiteralAppA4 θ =
    -(1 / 560) * (Real.exp (-4 * θ) + Real.exp (4 * θ)) +
      (8 / 315) * (Real.exp (-3 * θ) + Real.exp (3 * θ)) -
      (1 / 5) * (Real.exp (-2 * θ) + Real.exp (2 * θ)) +
      (8 / 5) * (Real.exp (-θ) + Real.exp θ) - 205 / 72 := by rfl

private theorem exp_pi_bounds : 20 < Real.exp Real.pi ∧ Real.exp Real.pi < 25 := by
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  refine ⟨calc (20 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
    _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
    _ = Real.exp ((3 : ℕ) * 1) := (Real.exp_nat_mul 1 3).symm
    _ < Real.exp Real.pi := Real.exp_lt_exp.mpr (by push_cast; linarith [Real.pi_gt_three]), ?_⟩
  have h5 : Real.exp Real.pi ^ 5 < (25 : ℝ) ^ 5 := calc
    Real.exp Real.pi ^ 5 = Real.exp ((5 : ℕ) * Real.pi) := (Real.exp_nat_mul Real.pi 5).symm
    _ < Real.exp ((16 : ℕ) * 1) := Real.exp_lt_exp.mpr (by push_cast; linarith [Real.pi_lt_d2])
    _ = Real.exp 1 ^ 16 := Real.exp_nat_mul 1 16
    _ < (2.72 : ℝ) ^ 16 := pow_lt_pow_left₀ he_lt (Real.exp_pos _).le (by decide)
    _ < (25 : ℝ) ^ 5 := by norm_num
  by_contra hge; push Not at hge
  exact not_le_of_gt h5 (pow_le_pow_left₀ (by norm_num) hge 5)

private theorem literal4_real_eval {θ s : ℝ} (hs : Complex.exp (I * ↑θ) = s) (hsi : (s : ℂ)⁻¹ = s) :
    staggered4G11LiteralAppA4 θ = ↑((27 * (1 - s) + Real.exp (-2 * θ) - Real.exp θ) / 24) ∧
    staggered4G21LiteralAppA4 θ = ↑((27 * (s - 1) + Real.exp (-θ) - Real.exp (2 * θ)) / 24) := by
  have hns : Complex.exp (-I * ↑θ) = s := by
    rw [show -I * (θ : ℂ) = -(I * ↑θ) by ring, Complex.exp_neg, hs, hsi]
  constructor
  · rw [staggered4G11LiteralAppA4_def, hns, show (-2 * (θ : ℂ)) = ↑(-2 * θ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; ring
  · rw [staggered4G21LiteralAppA4_def, hs, show -(θ : ℂ) = ↑(-θ) by push_cast; ring,
      show (2 * (θ : ℂ)) = ↑(2 * θ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; ring

/-- Counterexamples for `staggered4G11LiteralAppA4` and `staggered4G21LiteralAppA4` at `π` and `2π`
demonstrating loss of skew-adjointness and positive real product. -/
theorem staggered4G11LiteralAppA4_pi_ne :
    staggered4G11LiteralAppA4 Real.pi ≠ staggered4G11 Real.pi ∧
    star (staggered4G11LiteralAppA4 Real.pi) ≠ -staggered4G21LiteralAppA4 Real.pi ∧
    staggered4G11LiteralAppA4 Real.pi * staggered4G21LiteralAppA4 Real.pi ≠ -((7 / 3 : ℂ) ^ 2) ∧
    0 < (staggered4G11LiteralAppA4 (2 * Real.pi) *
      staggered4G21LiteralAppA4 (2 * Real.pi)).re := by
  have ⟨hpi_gt, hpi_lt⟩ := exp_pi_bounds
  have hn1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos] : -Real.pi < 0)
  have hn2 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos] : -2 * Real.pi < 0)
  have hp2 : 400 < Real.exp (2 * Real.pi) := by
    rw [show 2 * Real.pi = Real.pi + Real.pi by ring, Real.exp_add]; nlinarith
  have ⟨hg11, hg21⟩ := literal4_real_eval (θ := Real.pi) (s := -1)
    (by rw [mul_comm I, Complex.exp_pi_mul_I]; norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg11, staggered4G11_pi]; intro h; have hre := congrArg Complex.re h
    rw [Complex.ofReal_re, show ((7 / 3 : ℂ)).re = 7 / 3 by norm_num] at hre; linarith
  · rw [hg11, hg21]; intro h; have hre := congrArg Complex.re h
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.neg_re, Complex.ofReal_re] at hre
    linarith [Real.exp_pos (-2 * Real.pi)]
  · rw [hg11, hg21]; intro h; have hre := congrArg Complex.re h
    rw [← Complex.ofReal_mul, Complex.ofReal_re,
      show (-((7 / 3 : ℂ) ^ 2)).re = -(49 / 9 : ℝ) by norm_num] at hre
    nlinarith [Real.exp_pos (-2 * Real.pi)]
  · have ⟨hg1, hg2⟩ := literal4_real_eval (θ := 2 * Real.pi) (s := 1)
      (by rw [show I * ↑(2 * Real.pi) = 2 * (Real.pi : ℂ) * I by push_cast; ring,
        Complex.exp_two_pi_mul_I]; norm_num) (by norm_num)
    rw [hg1, hg2, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos_of_neg_of_neg
      (by linarith [Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos] : -2 * (2 * Real.pi) < 0)])
      (by linarith [Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos] : -(2 * Real.pi) < 0),
        Real.one_lt_exp_iff.mpr (by linarith [Real.pi_pos] : 0 < 2 * (2 * Real.pi))])

/-- Counterexample showing `staggered4G22LiteralAppA4 0 π = 0 ≠ staggered4G21 π` along `(0, π)`. -/
theorem staggered4G22LiteralAppA4_zero_pi_counterexample :
    staggered4G22LiteralAppA4 0 Real.pi = 0 ∧ staggered4G21 Real.pi ≠ 0 ∧
    staggered4G22LiteralAppA4 0 Real.pi ≠ staggered4G21 Real.pi := by
  have hz : staggered4G22LiteralAppA4 0 Real.pi = 0 := by simp [staggered4G22LiteralAppA4_def]
  have hne : staggered4G21 Real.pi ≠ 0 := by rw [staggered4G21_pi]; norm_num
  exact ⟨hz, hne, by rw [hz]; exact hne.symm⟩

/-- Counterexamples showing `centered8HLiteralAppA4 1 > 0` and disagreement with `centered8H`. -/
theorem centered8HLiteralAppA4_counterexamples :
    0 < centered8HLiteralAppA4 1 ∧ centered8HLiteralAppA4 1 ≠ centered8H 1 ∧
    centered8HLiteralAppA4 Real.pi ≠ centered8H Real.pi := by
  have hpoly (θ : ℝ) : centered8HLiteralAppA4 θ = 4 * ((Real.exp θ + Real.exp (-θ) - 2) / 4) -
      (4 / 3) * ((Real.exp θ + Real.exp (-θ) - 2) / 4) ^ 2 +
      (32 / 45) * ((Real.exp θ + Real.exp (-θ) - 2) / 4) ^ 3 -
      (16 / 35) * ((Real.exp θ + Real.exp (-θ) - 2) / 4) ^ 4 := by
    rw [centered8HLiteralAppA4_def, show -4 * θ = -(θ + θ + θ + θ) by ring,
      show 4 * θ = θ + θ + θ + θ by ring, show -3 * θ = -(θ + θ + θ) by ring,
      show 3 * θ = θ + θ + θ by ring, show -2 * θ = -(θ + θ) by ring, show 2 * θ = θ + θ by ring]
    simp only [Real.exp_neg, Real.exp_add]; field_simp [(Real.exp_pos θ).ne']; ring
  have h1pos : 0 < centered8HLiteralAppA4 1 := by
    rw [hpoly 1]; set u := (Real.exp 1 + Real.exp (-1) - 2) / 4
    have hu_gt : (0.17 : ℝ) < u := by
      simp only [u]; linarith [Real.exp_one_gt_d9, Real.exp_pos (-1 : ℝ)]
    have hu_lt : u < (0.43 : ℝ) := by
      simp only [u]
      linarith [Real.exp_one_lt_d9, Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    linarith [show 4 * u - (4 / 3) * u ^ 2 + (32 / 45) * u ^ 3 - (16 / 35) * u ^ 4 =
        u * (4 - (4 / 3) * u) + u ^ 3 * ((32 / 45) - (16 / 35) * u) by ring,
      show 0 < u * (4 - (4 / 3) * u) by nlinarith,
      mul_pos (pow_pos (by linarith : 0 < u) 3) (by linarith : 0 < 32 / 45 - (16 / 35) * u)]
  refine ⟨h1pos, by linarith [centered8H_nonpos 1], ?_⟩
  rw [hpoly Real.pi, centered8H_pi]; set u := (Real.exp Real.pi + Real.exp (-Real.pi) - 2) / 4
  have hu : (4.5 : ℝ) < u := by simp only [u]; linarith [exp_pi_bounds.1, Real.exp_pos (-Real.pi)]
  linarith [show 4 * u - (4 / 3) * u ^ 2 + (32 / 45) * u ^ 3 - (16 / 35) * u ^ 4 =
      u * (4 - (4 / 3) * u) + u ^ 3 * ((32 / 45) - (16 / 35) * u) by ring,
    show u * (4 - (4 / 3) * u) < -9 by nlinarith,
    mul_neg_of_pos_of_neg (pow_pos (by linarith : 0 < u) 3)
      (by linarith : 32 / 45 - (16 / 35) * u < 0)]

/-- Disagreement `centered8HLiteralAppA4 π ≠ centered8H π` at the Nyquist wavenumber. -/
theorem centered8HLiteralAppA4_pi_ne : centered8HLiteralAppA4 Real.pi ≠ centered8H Real.pi :=
  centered8HLiteralAppA4_counterexamples.2.2

end LiteralErrataCounterexamples

end Papers.arxiv_2211_00084

end

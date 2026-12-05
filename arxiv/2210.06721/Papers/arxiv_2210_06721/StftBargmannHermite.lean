module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannTransform

import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# Hermite Functions, Bargmann–STFT Identities, and Weyl–Heisenberg Kernels

This module formalizes the Rodrigues Hermite basis, short-time Fourier transform (STFT) and
Bargmann identities, repaired STFT window–signal swap symmetry, and Gaussian Weyl–Heisenberg
correlation kernels from Luis Daniel Abreu, *Local maxima of white noise spectrograms and Gaussian
Entire Functions* (`arXiv:2210.06721`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.06721».hermiteFun`, `Papers.«arxiv-2210.06721».hermiteFunLp`,
  `Papers.«arxiv-2210.06721».hermiteFunBasis`: Rodrigues-normalized Hermite functions and their
  orthonormal Hilbert basis of `L²(ℝ, ℂ)`.
* `Papers.«arxiv-2210.06721».integral_norm_stft_sq_of_norm_eq_one`,
  `Papers.«arxiv-2210.06721».bargmann_stft_hermiteZero`,
  `Papers.«arxiv-2210.06721».bargmannTransformPi_hermiteFunLp`,
  `Papers.«arxiv-2210.06721».stft_hermiteFunZero_hermiteFunLp`,
  `Papers.«arxiv-2210.06721».stft_hermiteFunOne_hermiteFunLp`: STFT `L²` isometry and exact
  Bargmann–STFT formulas for `h₀` and `h₁` against the Hermite basis.
* `Papers.«arxiv-2210.06721».stftFun_swap_symm`, `Papers.«arxiv-2210.06721».stft_swap_symm`,
  `Papers.«arxiv-2210.06721».norm_stft_swap`: window–signal swap symmetry of the STFT.
* `Papers.«arxiv-2210.06721».weylHeisenbergKernel`,
  `Papers.«arxiv-2210.06721».weylHeisenbergKernel_eq_phase_mul_stft_self`,
  `Papers.«arxiv-2210.06721».weylHeisenbergKernel_hermiteFunLp`: Weyl–Heisenberg correlation
  kernel and its Laguerre polynomial evaluation for all Hermite windows `h_r`.

## Source correspondence

* Section 2.1 (`\label{eq_stft}`, `\label{Bargmann}`, `\label{hermiteT}`, `21136FIN.tex:251-293`):
  `integral_norm_stft_sq_of_norm_eq_one`, `bargmann_stft_hermiteZero`, `hermiteFun`,
  `hermiteFunLp`, `hermiteFunBasis`, `stft_hermiteFunZero_hermiteFunLp`.
* Sections 5.2–5.4 (`21136FIN.tex:1333-1430`): `stft_hermiteFunOne_hermiteFunLp`,
  `weylHeisenbergKernel`, `weylHeisenbergKernel_eq_phase_mul_stft_self`,
  `weylHeisenbergKernel_hermiteFunLp`, `stftFun_swap_symm`, `stft_swap_symm`, `norm_stft_swap`.

## Formalization notes

* Sections 5.2–5.3 (`21136FIN.tex:1336, 1370, 1375-1377`): inline displays write `/\pi` where the
  Hermite expansion uses `\bar{z}/\sqrt{\pi}` matching `\label{hermiteT}`, and the self-STFT
  kernel representation carries the phase `exp(2 i x' (y - y'))`.
* Section 5.3 (`21136FIN.tex:1384-1394`): the printed exponent
  `e^{i(x' y' - x y)} e^{-\frac{1}{2}(|z|^2 - |z'|^2)}` has sign typos; the Hermitian kernel has
  `e^{i(x y - x' y')} e^{-\frac{1}{2}(|z|^2 + |z'|^2)} e^{z \overline{z'}} L_r(|z - z'|^2)`.
* Section 5.4 (`21136FIN.tex:1421-1429`):
  `V_g f(x, \xi) = e^{-2\pi i \xi x} \overline{V_f g(-x, -\xi)}`, giving
  `|V_g f(x, \xi)| = |V_f g(-x, -\xi)|`.
-/

public section
noncomputable section
open MeasureTheory Polynomial
open scoped ComplexConjugate InnerProductSpace Nat
namespace Papers.arxiv_2210_06721

/-! ### 1. Hermite Functions via the Rodrigues Formula -/

/-- `L²`-normalized Hermite function `h_r(t)` defined by the Rodrigues formula
`h_r(t) = (2^{1/4} / √(r!)) * (-1 / (2√π))^r * exp(π t²) * (d^r / dt^r)(exp(-2π t²))`. -/
def hermiteFun (r : ℕ) (t : ℝ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (r.factorial : ℝ) * (-1 / (2 * Real.sqrt Real.pi)) ^ r *
    Real.exp (Real.pi * t ^ 2) *
    iteratedDeriv r (fun s : ℝ ↦ Real.exp (-2 * Real.pi * s ^ 2)) t : ℝ) : ℂ)

/-- Unapplied definitional unfolding of `hermiteFun`. -/
theorem hermiteFun_def (r : ℕ) :
    hermiteFun r = fun t ↦
      (((2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (r.factorial : ℝ) * (-1 / (2 * Real.sqrt Real.pi)) ^ r *
        Real.exp (Real.pi * t ^ 2) *
        iteratedDeriv r (fun s : ℝ ↦ Real.exp (-2 * Real.pi * s ^ 2)) t : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem hermiteFun_apply (r : ℕ) (t : ℝ) :
    hermiteFun r t =
      (((2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (r.factorial : ℝ) * (-1 / (2 * Real.sqrt Real.pi)) ^ r *
        Real.exp (Real.pi * t ^ 2) *
        iteratedDeriv r (fun s : ℝ ↦ Real.exp (-2 * Real.pi * s ^ 2)) t : ℝ) : ℂ) := by rfl

private lemma rpow_quarter_two_eq : (2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt 2) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]; norm_num

private lemma hermiteFun_eq_aeval_hermite (r : ℕ) (t : ℝ) :
    hermiteFun r t =
      (((2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (r.factorial : ℝ) *
        aeval (2 * Real.sqrt Real.pi * t) (hermite r) * Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ) := by
  rw [hermiteFun_apply]; congr 1
  let c : ℝ := 2 * Real.sqrt Real.pi
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2 / 2))
  have hg_smooth : ContDiff ℝ r g :=
    (Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2).neg).of_le le_top
  have hcomp : (fun s : ℝ ↦ Real.exp (-2 * Real.pi * s ^ 2)) = fun s : ℝ ↦ g (c * s) := by
    funext s; dsimp only [g, c]; congr 1; rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  have hiter := congrFun (iteratedDeriv_comp_const_mul hg_smooth c) t
  rw [← hcomp] at hiter
  rw [hiter, iteratedDeriv_eq_iterate, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  have hc_ne : c ≠ 0 := by dsimp only [c]; positivity
  have hexp : Real.exp (Real.pi * t ^ 2) * Real.exp (-((c * t) ^ 2 / 2)) =
      Real.exp (-Real.pi * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c]
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  have hpow : (-1 / c) ^ r * c ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← mul_pow, ← mul_pow, show -1 / c * c * (-1 : ℝ) = 1 by field_simp [hc_ne], one_pow]
  change (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (r.factorial : ℝ) * (-1 / c) ^ r *
      Real.exp (Real.pi * t ^ 2) *
      (c ^ r * ((-1 : ℝ) ^ r * (aeval (c * t)) (hermite r) * Real.exp (-((c * t) ^ 2 / 2)))) =
    (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (r.factorial : ℝ) *
      (aeval (c * t)) (hermite r) * Real.exp (-Real.pi * t ^ 2)
  linear_combination (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (r.factorial : ℝ) *
    (aeval (c * t)) (hermite r) *
    (((-1 / c) ^ r * c ^ r * (-1 : ℝ) ^ r) * hexp + Real.exp (-Real.pi * t ^ 2) * hpow)

/-- `hermiteFun r` agrees with the unitary dilation `Gabor.dilateFun (Real.sqrt Real.pi)⁻¹`
applied to `Complex.scaledHermiteFunction r`. -/
theorem hermiteFun_eq_dilateFun_scaledHermiteFunction (r : ℕ) :
    hermiteFun r = Gabor.dilateFun (Real.sqrt Real.pi)⁻¹ (Complex.scaledHermiteFunction r) := by
  funext t
  rw [hermiteFun_eq_aeval_hermite, Gabor.dilateFun_apply, div_inv_eq_mul,
    Complex.scaledHermiteFunction_def, TauCeti.hermiteFunction_def, Real.sqrt_inv,
    Complex.ofReal_inv, inv_inv, ← Complex.ofReal_mul]; congr 1
  have harg : Real.sqrt 2 * (t * Real.sqrt Real.pi) * Real.sqrt 2 = 2 * Real.sqrt Real.pi * t := by
    rw [show Real.sqrt 2 * (t * Real.sqrt Real.pi) * Real.sqrt 2 =
      (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi * t by ring, Real.mul_self_sqrt zero_le_two]
  have hexp : -((Real.sqrt 2 * (t * Real.sqrt Real.pi)) ^ 2 / 2) = -Real.pi * t ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]; ring
  have hsspi_ne : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := by positivity
  rw [harg, hexp, Real.sqrt_mul (Nat.cast_nonneg _), rpow_quarter_two_eq]; field_simp [hsspi_ne]

/-- Every Rodrigues Hermite function `hermiteFun r` is continuous on `ℝ`. -/
theorem continuous_hermiteFun (r : ℕ) : Continuous (hermiteFun r) := by
  rw [hermiteFun_eq_dilateFun_scaledHermiteFunction, Gabor.dilateFun_def]
  exact continuous_const.mul
    ((Complex.continuous_scaledHermiteFunction r).comp (continuous_id.div_const _))

/-- Every Rodrigues Hermite function `hermiteFun r` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_hermiteFun (r : ℕ) : MemLp (hermiteFun r) 2 (volume : Measure ℝ) := by
  have hs : 0 < (Real.sqrt Real.pi)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hae := Gabor.coeFn_dilateLp_toLp hs (Complex.memLp_two_scaledHermiteFunction r)
  rw [← hermiteFun_eq_dilateFun_scaledHermiteFunction] at hae; exact (Lp.memLp _).ae_eq hae

/-- The zeroth Hermite function `hermiteFun 0` equals `Gabor.gaussianWindow`. -/
theorem hermiteFun_zero_eq_gaussianWindow : hermiteFun 0 = Gabor.gaussianWindow := by
  funext t; rw [hermiteFun_eq_aeval_hermite, Gabor.gaussianWindow_apply]
  simp only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one, hermite_zero,
    map_one, mul_one, Complex.ofReal_mul, Complex.ofReal_exp, neg_mul]
  push_cast; rfl

/-- Pointwise evaluation `hermiteFun 0 t = Gabor.gaussianWindow t`. -/
theorem hermiteFun_zero_apply (t : ℝ) : hermiteFun 0 t = Gabor.gaussianWindow t :=
  congrFun hermiteFun_zero_eq_gaussianWindow t

/-- Pointwise relation `hermiteFun 1 t = (√π)⁻¹ * Gabor.hermiteWindowOne t`. -/
theorem hermiteFun_one_eq (t : ℝ) :
    hermiteFun 1 t = ((Real.sqrt Real.pi)⁻¹ : ℂ) * Gabor.hermiteWindowOne t := by
  rw [hermiteFun_eq_aeval_hermite, Gabor.hermiteWindowOne_apply]
  simp only [Nat.factorial_one, Nat.cast_one, Real.sqrt_one, div_one, hermite_one, aeval_X]
  have h2 : (2 : ℝ) ^ (5 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * 2 := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hpi : (Real.sqrt Real.pi)⁻¹ * Real.pi = Real.sqrt Real.pi := by
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; exact (Real.sq_sqrt Real.pi_pos.le).symm
  have hexp : Complex.exp (-(Real.pi * (t : ℂ) ^ 2)) = ((Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  rw [hexp, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  rw [h2]; linear_combination -(2 : ℝ) ^ (1 / 4 : ℝ) * 2 * t * Real.exp (-Real.pi * t ^ 2) * hpi

/-- The `r`-th Hermite basis element in `L²(ℝ, ℂ)`. -/
def hermiteFunLp (r : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.dilateLp (Real.sqrt Real.pi)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
    (Complex.scaledHermiteHilbertBasis r)

/-- Definitional unfolding of `hermiteFunLp`. -/
theorem hermiteFunLp_def (r : ℕ) :
    hermiteFunLp r = Gabor.dilateLp (Real.sqrt Real.pi)⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (Complex.scaledHermiteHilbertBasis r) := by rfl

/-- Almost-everywhere representative of `hermiteFunLp r`. -/
theorem coeFn_hermiteFunLp (r : ℕ) : (⇑(hermiteFunLp r) : ℝ → ℂ) =ᵐ[volume] hermiteFun r := by
  rw [hermiteFunLp_def, Complex.scaledHermiteHilbertBasis_eq_toLp,
    hermiteFun_eq_dilateFun_scaledHermiteFunction]
  exact Gabor.coeFn_dilateLp_toLp (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
    (Complex.memLp_two_scaledHermiteFunction r)

/-- Identification of `hermiteFunLp r` with `(memLp_two_hermiteFun r).toLp (hermiteFun r)`. -/
theorem hermiteFunLp_eq_toLp (r : ℕ) :
    hermiteFunLp r = (memLp_two_hermiteFun r).toLp (hermiteFun r) :=
  Lp.ext ((coeFn_hermiteFunLp r).trans (memLp_two_hermiteFun r).coeFn_toLp.symm)

/-- The zeroth `L²` Hermite function coincides with `Gabor.gaussianWindowLp`. -/
@[simp]
theorem hermiteFunLp_zero : hermiteFunLp 0 = Gabor.gaussianWindowLp := by
  apply Lp.ext
  filter_upwards [coeFn_hermiteFunLp 0, Gabor.coeFn_gaussianWindowLp] with t ht hg
  rw [ht, hg, hermiteFun_zero_apply]

/-- Relation `hermiteFunLp 1 = (√π)⁻¹ • Gabor.hermiteWindowOneLp` in `L²(ℝ, ℂ)`. -/
theorem hermiteFunLp_one :
    hermiteFunLp 1 = ((Real.sqrt Real.pi)⁻¹ : ℂ) • Gabor.hermiteWindowOneLp := by
  apply Lp.ext
  filter_upwards [coeFn_hermiteFunLp 1,
    Lp.coeFn_smul (((Real.sqrt Real.pi)⁻¹ : ℂ)) Gabor.hermiteWindowOneLp,
    Gabor.coeFn_hermiteWindowOneLp] with t ht hsmul hg
  rw [ht, hsmul, Pi.smul_apply, smul_eq_mul, hg, hermiteFun_one_eq]

/-- Each `hermiteFunLp r` has unit `L²` norm. -/
@[simp]
theorem norm_hermiteFunLp (r : ℕ) : ‖hermiteFunLp r‖ = 1 := by
  rw [hermiteFunLp_def, LinearIsometryEquiv.norm_map]
  exact Complex.scaledHermiteHilbertBasis.orthonormal.1 r

/-- Orthonormal `HilbertBasis` of `L²(ℝ, ℂ)` formed by the Rodrigues Hermite functions. -/
def hermiteFunBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.ofRepr
    ((Gabor.dilateLp (Real.sqrt Real.pi)⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))).symm.trans
        Complex.scaledHermiteHilbertBasis.repr)

@[simp]
theorem coe_hermiteFunBasis : ⇑hermiteFunBasis = hermiteFunLp := by
  funext r
  have h := hermiteFunBasis.repr_self r
  simp only [hermiteFunBasis, LinearIsometryEquiv.trans_apply] at h
  have h2 := congrArg Complex.scaledHermiteHilbertBasis.repr.symm h
  rw [LinearIsometryEquiv.symm_apply_apply, HilbertBasis.repr_symm_single] at h2
  exact (LinearIsometryEquiv.symm_apply_eq _).mp h2

/-- Evaluation of `hermiteFunBasis` at index `r`. -/
theorem hermiteFunBasis_apply (r : ℕ) : hermiteFunBasis r = hermiteFunLp r :=
  congrFun coe_hermiteFunBasis r

/-- The sequence `hermiteFunLp` is orthonormal in `L²(ℝ, ℂ)`. -/
theorem orthonormal_hermiteFunLp : Orthonormal ℂ hermiteFunLp := by
  rw [← coe_hermiteFunBasis]; exact hermiteFunBasis.orthonormal

/-! ### 2. STFT Isometry and Bargmann–STFT Identities -/

/-- When `‖g‖ = 1`, `Gabor.stft g` is an `L²` isometry: `∫_{(x, ξ)} ‖V_g f (x, ξ)‖² = ‖f‖²`. -/
theorem integral_norm_stft_sq_of_norm_eq_one {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : ‖g‖ = 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ p : ℝ × ℝ, ‖Gabor.stft g f p.1 p.2‖ ^ 2) = ‖f‖ ^ 2 := by
  rw [Gabor.integral_norm_stft_sq, hg, one_pow, mul_one]

/-- Bargmann–STFT identity with the zeroth Hermite window `hermiteFunLp 0`:
`exp(-i π x ξ + (π / 2) ‖z‖²) * V_{h₀} f (x, -ξ) = B_π f (z)` for `z = x + i ξ`. -/
theorem bargmann_stft_hermiteZero (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Complex.exp (-Complex.I * Real.pi * z.re * z.im + (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) *
      Gabor.stft (hermiteFunLp 0) f z.re (-z.im) = Gabor.bargmannTransformPi f z := by
  rw [hermiteFunLp_zero, mul_comm, ← Gabor.stft_gaussianWindowLp_mul_bargmannEta f z]
  congr 1; rw [Gabor.bargmannEta_apply]; congr 1; ring

private lemma bargmannPi_const_eq :
    (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) = (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  have h1 : Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have h2 : (Real.sqrt Real.pi)⁻¹ = Real.pi ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have h3 : (2 / Real.pi) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi ^ (-(1 / 4 : ℝ)) := by
    rw [Real.div_rpow zero_le_two Real.pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le]
  rw [h1, h2, h3, mul_assoc, ← Real.rpow_add Real.pi_pos]; norm_num

/-- The `π`-scaled Bargmann transform sends `hermiteFunLp k` to `((√π * z) ^ k) / √(k!)`. -/
theorem bargmannTransformPi_hermiteFunLp (k : ℕ) (z : ℂ) :
    Gabor.bargmannTransformPi (hermiteFunLp k) z =
      ((Real.sqrt Real.pi : ℂ) * z) ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by
  rw [Gabor.bargmannTransformPi_apply]
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq_pi : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hc_ne : (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  let w : ℂ := (Real.sqrt Real.pi : ℂ) * z
  have hae : (fun t : ℝ ↦ (hermiteFunLp k : ℝ → ℂ) t *
      Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
        (Real.pi / 2 : ℂ) * z ^ 2)) =ᵐ[volume]
      fun t : ℝ ↦ (((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
        (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)⁻¹) *
        (Complex.scaledHermiteFunction k (Real.sqrt Real.pi * t) *
          Complex.bargmannKernel w (Real.sqrt Real.pi * t)) := by
    filter_upwards [coeFn_hermiteFunLp k] with t ht
    rw [ht, hermiteFun_eq_dilateFun_scaledHermiteFunction, Gabor.dilateFun_apply, div_inv_eq_mul,
      Real.sqrt_inv, Complex.ofReal_inv, inv_inv, mul_comm t (Real.sqrt Real.pi),
      Complex.bargmannKernel_apply]
    have hexp : 2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) * w -
        ((Real.sqrt Real.pi * t : ℝ) ^ 2 : ℂ) - w ^ 2 / 2 =
        2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2 := by
      dsimp only [w]; push_cast
      linear_combination (2 * (t : ℂ) * z - (t : ℂ) ^ 2 - z ^ 2 / 2) * hsq_pi
    push_cast at hexp ⊢; rw [hexp]; field_simp [hc_ne]
  have hcov := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.scaledHermiteFunction k u * Complex.bargmannKernel w u) (Real.sqrt Real.pi)
  rw [abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul, ← Complex.bargmannIntegral_apply,
    Complex.bargmannIntegral_scaledHermiteFunction] at hcov
  rw [integral_congr_ae hae, integral_const_mul, hcov]
  rw [show (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
        (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)⁻¹) *
          ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (w ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)))) =
      ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ)) * (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)⁻¹ *
        (w ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) by ring,
    bargmannPi_const_eq, mul_inv_cancel₀ hc_ne, one_mul]

private lemma inv_bargmannEta_div_sqrt_pi (z : ℂ) :
    (Gabor.bargmannEta (z / (Real.sqrt Real.pi : ℂ)))⁻¹ =
      Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) * ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hsq_pi : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hnorm : ‖z / (Real.sqrt Real.pi : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / Real.pi := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, div_pow,
      Real.sq_sqrt Real.pi_pos.le]
  rw [Gabor.bargmannEta_apply, Complex.div_ofReal_re, Complex.div_ofReal_im,
    ← Complex.ofReal_pow, hnorm, ← Complex.exp_neg, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hs_ne, hpi_ne]; rw [hsq_pi]; ring

/-- Exact STFT of `hermiteFunLp k` with respect to the Gaussian window `hermiteFunLp 0` at
`conj z / √π`: `V_{h₀} h_k (x / √π, -ξ / √π) = exp(i x ξ) * exp(-‖z‖² / 2) * (z^k / √(k!))`. -/
theorem stft_hermiteFunZero_hermiteFunLp (k : ℕ) (z : ℂ) :
    Gabor.stft (hermiteFunLp 0) (hermiteFunLp k)
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) =
      Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) * ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) *
        (z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) := by
  let w : ℂ := z / (Real.sqrt Real.pi : ℂ)
  have hs_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show z.re / Real.sqrt Real.pi = w.re from (Complex.div_ofReal_re z _).symm,
    show -z.im / Real.sqrt Real.pi = -w.im by rw [neg_div, ← Complex.div_ofReal_im],
    hermiteFunLp_zero]
  have h := Gabor.stft_gaussianWindowLp_mul_bargmannEta (hermiteFunLp k) w
  rw [bargmannTransformPi_hermiteFunLp, mul_div_cancel₀ z hs_ne] at h
  have h2 := congrArg (fun u ↦ u * (Gabor.bargmannEta w)⁻¹) h
  rw [mul_assoc, mul_inv_cancel₀ (Gabor.bargmannEta_ne_zero w), mul_one,
    inv_bargmannEta_div_sqrt_pi] at h2
  rw [h2]; ring

/-- Pointwise `stftFun` form of the Gaussian-window STFT of `hermiteFun k`. -/
theorem stftFun_gaussianWindow_hermiteFun (k : ℕ) (z : ℂ) :
    Gabor.stftFun Gabor.gaussianWindow (hermiteFun k)
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) =
      Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) * ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) *
        (z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) := by
  rw [← Gabor.stft_toLp_eq_stftFun Gabor.memLp_two_gaussianWindow (memLp_two_hermiteFun k),
    ← Gabor.gaussianWindowLp_def, ← hermiteFunLp_eq_toLp, ← hermiteFunLp_zero,
    stft_hermiteFunZero_hermiteFunLp]

/-- Exact STFT of `hermiteFunLp k` with respect to the first Hermite window `hermiteFunLp 1` at
`conj z / √π`, valid uniformly for all `k : ℕ`:
`V_{h₁} h_k (x / √π, -ξ / √π) = exp(i x ξ) * exp(-‖z‖² / 2) * ((k z^{k-1} - conj z * z^k) / √(k!))`
for `z = x + i ξ`. -/
theorem stft_hermiteFunOne_hermiteFunLp (k : ℕ) (z : ℂ) :
    Gabor.stft (hermiteFunLp 1) (hermiteFunLp k)
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) =
      Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) * ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) *
        (((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) := by
  let s : ℂ := (Real.sqrt Real.pi : ℂ)
  let w : ℂ := z / s
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show z.re / Real.sqrt Real.pi = w.re from (Complex.div_ofReal_re z _).symm,
    show -z.im / Real.sqrt Real.pi = -w.im by rw [neg_div, ← Complex.div_ofReal_im],
    hermiteFunLp_one, Gabor.stft_smul_left,
    show star ((Real.sqrt Real.pi)⁻¹ : ℂ) = s⁻¹ by simp [s, Complex.conj_ofReal]]
  have hfn : (Gabor.bargmannTransformPi (hermiteFunLp k) : ℂ → ℂ) =
      fun ζ : ℂ ↦ (s ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) * ζ ^ k := by
    funext ζ; rw [bargmannTransformPi_hermiteFunLp, mul_pow, mul_div_right_comm]
  have hterm1 : s⁻¹ * deriv (Gabor.bargmannTransformPi (hermiteFunLp k) : ℂ → ℂ) w =
      (k : ℂ) * z ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by
    rw [hfn, deriv_const_mul _ (differentiableAt_id.pow k), deriv_pow_field]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hpow : s⁻¹ * s ^ (m + 1) * w ^ m = z ^ m := by
        rw [pow_succ', inv_mul_cancel_left₀ hs_ne, ← mul_pow, mul_div_cancel₀ z hs_ne]
      linear_combination ((m + 1 : ℕ) : ℂ) / ((Real.sqrt ((m + 1).factorial : ℝ) : ℝ) : ℂ) * hpow
  have hterm2 : s⁻¹ * ((Real.pi : ℂ) * conj w * Gabor.bargmannTransformPi (hermiteFunLp k) w) =
      conj z * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by
    rw [bargmannTransformPi_hermiteFunLp, mul_div_cancel₀ z hs_ne,
      show conj w = conj z / s by simp [w, s, map_div₀, Complex.conj_ofReal],
      show (Real.pi : ℂ) = s * s by
        dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]]
    field_simp [hs_ne]
  have hmul := congrArg (fun u ↦ s⁻¹ * u * (Gabor.bargmannEta w)⁻¹)
    (Gabor.stft_hermiteWindowOneLp_mul_bargmannEta (hermiteFunLp k) w)
  rw [mul_assoc s⁻¹, mul_assoc (Gabor.stft _ _ _ _),
    mul_inv_cancel₀ (Gabor.bargmannEta_ne_zero w), mul_one, mul_sub, hterm1, hterm2, ← sub_div,
    inv_bargmannEta_div_sqrt_pi] at hmul
  rw [hmul]; ring

/-- Pointwise `stftFun` form of the first-Hermite-window STFT of `hermiteFun k`. -/
theorem stftFun_hermiteFunOne_hermiteFun (k : ℕ) (z : ℂ) :
    Gabor.stftFun (hermiteFun 1) (hermiteFun k)
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) =
      Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) * ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) *
        (((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) := by
  rw [← Gabor.stft_toLp_eq_stftFun (memLp_two_hermiteFun 1) (memLp_two_hermiteFun k),
    ← hermiteFunLp_eq_toLp, ← hermiteFunLp_eq_toLp, stft_hermiteFunOne_hermiteFunLp]

/-! ### 3. Repaired STFT Window–Signal Swap Symmetry -/

/-- Window–signal swap symmetry for `Gabor.stftFun`:
`V_g f (x, ξ) = exp(-2π i ξ x) * conj (V_f g (-x, -ξ))`. -/
theorem stftFun_swap_symm (g f : ℝ → ℂ) (x ξ : ℝ) :
    Gabor.stftFun g f x ξ =
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
        conj (Gabor.stftFun f g (-x) (-ξ)) := by
  rw [Gabor.stftFun_apply, Gabor.stftFun_apply, ← integral_add_right_eq_self _ x,
    ← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, sub_neg_eq_add, map_mul, map_mul, ← RCLike.star_def, star_star,
    RCLike.star_def, ← Complex.exp_conj]
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
      Complex.exp (conj (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((-ξ : ℝ) : ℂ))) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t + x : ℝ) : ℂ) * (ξ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast
    simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  linear_combination -f (t + x) * conj (g t) * hexp

/-- Window–signal swap symmetry for `Gabor.stft`:
`V_g f (x, ξ) = exp(-2π i ξ x) * conj (V_f g (-x, -ξ))`. -/
theorem stft_swap_symm (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ξ : ℝ) :
    Gabor.stft g f x ξ =
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
        conj (Gabor.stft f g (-x) (-ξ)) := by
  rw [Gabor.stft_eq_integral, Gabor.stft_eq_integral, ← Gabor.stftFun_apply,
    ← Gabor.stftFun_apply, stftFun_swap_symm]

/-- Modulus swap symmetry `‖V_g f (x, ξ)‖ = ‖V_f g (-x, -ξ)‖`. -/
theorem norm_stft_swap (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ξ : ℝ) :
    ‖Gabor.stft g f x ξ‖ = ‖Gabor.stft f g (-x) (-ξ)‖ := by
  rw [stft_swap_symm, norm_mul, RCLike.norm_conj,
    show -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ) =
      ((-2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### 4. Weyl–Heisenberg Correlation Kernel and Laguerre Evaluation -/

/-- The Weyl–Heisenberg correlation kernel associated with a window `g ∈ L²(ℝ, ℂ)`:
`K_g(z, z') = ∑' k, V_g h_k (conj z / √π) * conj (V_g h_k (conj z' / √π))`. -/
def weylHeisenbergKernel (g : Lp ℂ 2 (volume : Measure ℝ)) (z z' : ℂ) : ℂ :=
  ∑' k : ℕ,
    Gabor.stft g (hermiteFunLp k) (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) *
      conj (Gabor.stft g (hermiteFunLp k) (z'.re / Real.sqrt Real.pi) (-z'.im / Real.sqrt Real.pi))

/-- Unapplied definitional unfolding of `weylHeisenbergKernel`. -/
theorem weylHeisenbergKernel_def (g : Lp ℂ 2 (volume : Measure ℝ)) :
    weylHeisenbergKernel g = fun z z' ↦ ∑' k : ℕ,
      Gabor.stft g (hermiteFunLp k) (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) *
        conj (Gabor.stft g (hermiteFunLp k)
          (z'.re / Real.sqrt Real.pi) (-z'.im / Real.sqrt Real.pi)) := by rfl

@[simp, grind =]
theorem weylHeisenbergKernel_apply (g : Lp ℂ 2 (volume : Measure ℝ)) (z z' : ℂ) :
    weylHeisenbergKernel g z z' = ∑' k : ℕ,
      Gabor.stft g (hermiteFunLp k) (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) *
        conj (Gabor.stft g (hermiteFunLp k)
          (z'.re / Real.sqrt Real.pi) (-z'.im / Real.sqrt Real.pi)) := by rfl

/-- Parseval `HasSum` expansion of the inner product of two time-frequency shifts of `g` along the
orthonormal Hermite basis `hermiteFunLp`. -/
theorem hasSum_stft_hermiteFunLp_mul_conj (g : Lp ℂ 2 (volume : Measure ℝ)) (u v u' v' : ℝ) :
    HasSum
      (fun k : ℕ ↦ Gabor.stft g (hermiteFunLp k) u v * conj (Gabor.stft g (hermiteFunLp k) u' v'))
      ⟪Gabor.timeFreqShiftLp u v g, Gabor.timeFreqShiftLp u' v' g⟫_ℂ := by
  refine (hermiteFunBasis.hasSum_inner_mul_inner
    (Gabor.timeFreqShiftLp u v g) (Gabor.timeFreqShiftLp u' v' g)).congr_fun fun k ↦ ?_
  rw [coe_hermiteFunBasis, Gabor.stft_apply, Gabor.stft_apply, inner_conj_symm]

/-- Summability of the Hermite STFT correlation series for any `g ∈ L²(ℝ, ℂ)`. -/
theorem summable_stft_hermiteFunLp_mul_conj (g : Lp ℂ 2 (volume : Measure ℝ)) (u v u' v' : ℝ) :
    Summable (fun k : ℕ ↦
      Gabor.stft g (hermiteFunLp k) u v * conj (Gabor.stft g (hermiteFunLp k) u' v')) :=
  (hasSum_stft_hermiteFunLp_mul_conj g u v u' v').summable

/-- Parseval identity `∑_{k=0}^∞ ‖V_g h_k (u, v)‖² = ‖g‖²` at every phase-space point `(u, v)`. -/
theorem hasSum_stft_hermiteFunLp_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) (u v : ℝ) :
    HasSum (fun k : ℕ ↦ ‖Gabor.stft g (hermiteFunLp k) u v‖ ^ 2) (‖g‖ ^ 2) := by
  have h := (hasSum_stft_hermiteFunLp_mul_conj g u v u v).map Complex.reCLM
    Complex.reCLM.continuous
  have hsum : Complex.reCLM ⟪Gabor.timeFreqShiftLp u v g, Gabor.timeFreqShiftLp u v g⟫_ℂ =
      ‖g‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map, Complex.reCLM_apply]
    norm_cast
  rw [hsum] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Complex.mul_conj', Complex.reCLM_apply]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- `HasSum` expansion of `weylHeisenbergKernel g z z'`. -/
theorem hasSum_weylHeisenbergKernel (g : Lp ℂ 2 (volume : Measure ℝ)) (z z' : ℂ) :
    HasSum (fun k : ℕ ↦
      Gabor.stft g (hermiteFunLp k) (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) *
        conj (Gabor.stft g (hermiteFunLp k)
          (z'.re / Real.sqrt Real.pi) (-z'.im / Real.sqrt Real.pi)))
      (weylHeisenbergKernel g z z') := by
  rw [weylHeisenbergKernel_apply]
  exact (summable_stft_hermiteFunLp_mul_conj g _ _ _ _).hasSum

/-- Inner-product representation of `weylHeisenbergKernel g z z'` via `Gabor.timeFreqShiftLp`. -/
theorem weylHeisenbergKernel_eq_inner (g : Lp ℂ 2 (volume : Measure ℝ)) (z z' : ℂ) :
    weylHeisenbergKernel g z z' =
      ⟪Gabor.timeFreqShiftLp (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) g,
        Gabor.timeFreqShiftLp (z'.re / Real.sqrt Real.pi) (-z'.im / Real.sqrt Real.pi) g⟫_ℂ := by
  rw [weylHeisenbergKernel_apply]
  exact (hasSum_stft_hermiteFunLp_mul_conj g _ _ _ _).tsum_eq

/-- Integral representation of the Weyl–Heisenberg correlation kernel `weylHeisenbergKernel g`. -/
theorem weylHeisenbergKernel_eq_integral (g : Lp ℂ 2 (volume : Measure ℝ)) (z z' : ℂ) :
    weylHeisenbergKernel g z z' = ∫ t : ℝ,
      Complex.exp (-2 * (Real.sqrt Real.pi : ℂ) * Complex.I *
        ((z'.im - z.im : ℝ) : ℂ) * (t : ℂ)) *
        (g : ℝ → ℂ) (t - z'.re / Real.sqrt Real.pi) *
        conj ((g : ℝ → ℂ) (t - z.re / Real.sqrt Real.pi)) := by
  have hs_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_s : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [weylHeisenbergKernel_eq_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Gabor.coeFn_timeFreqShiftLp (z.re / Real.sqrt Real.pi)
      (-z.im / Real.sqrt Real.pi) g,
    Gabor.coeFn_timeFreqShiftLp (z'.re / Real.sqrt Real.pi)
      (-z'.im / Real.sqrt Real.pi) g] with t h1 h2
  rw [h1, h2, Gabor.timeFreqShiftFun_apply, Gabor.timeFreqShiftFun_apply,
    RCLike.inner_apply, map_mul, ← Complex.exp_conj]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((-z'.im / Real.sqrt Real.pi : ℝ) : ℂ) * (t : ℂ)) *
      Complex.exp (conj (2 * (Real.pi : ℂ) * Complex.I *
        ((-z.im / Real.sqrt Real.pi : ℝ) : ℂ) * (t : ℂ))) =
      Complex.exp (-2 * (Real.sqrt Real.pi : ℂ) * Complex.I *
        ((z'.im - z.im : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast
    simp only [map_mul, map_ofNat, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_I]
    rw [hpi_s]; field_simp [hs_ne]; ring
  linear_combination (g : ℝ → ℂ) (t - z'.re / Real.sqrt Real.pi) *
    conj ((g : ℝ → ℂ) (t - z.re / Real.sqrt Real.pi)) * hexp

/-- Self-STFT representation of the Weyl–Heisenberg correlation kernel:
`K_g(z, z') = exp(2 i x' (y - y')) * V_g g ((x - x') / √π, (y' - y) / √π)`. -/
theorem weylHeisenbergKernel_eq_phase_mul_stft_self (g : Lp ℂ 2 (volume : Measure ℝ)) (z z' : ℂ) :
    weylHeisenbergKernel g z z' =
      Complex.exp (2 * Complex.I * (z'.re : ℂ) * ((z.im - z'.im : ℝ) : ℂ)) *
        Gabor.stft g g ((z.re - z'.re) / Real.sqrt Real.pi)
          ((z'.im - z.im) / Real.sqrt Real.pi) := by
  have hs_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_s : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [weylHeisenbergKernel_eq_integral, Gabor.stft_eq_integral,
    ← integral_add_right_eq_self _ (z'.re / Real.sqrt Real.pi), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only
  rw [add_sub_cancel_right, show s + z'.re / Real.sqrt Real.pi - z.re / Real.sqrt Real.pi =
      s - (z.re - z'.re) / Real.sqrt Real.pi by ring, RCLike.star_def,
    show Complex.exp (-2 * (Real.sqrt Real.pi : ℂ) * Complex.I *
          ((z'.im - z.im : ℝ) : ℂ) * ((s + z'.re / Real.sqrt Real.pi : ℝ) : ℂ)) =
        Complex.exp (2 * Complex.I * (z'.re : ℂ) * ((z.im - z'.im : ℝ) : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) *
            (((z'.im - z.im) / Real.sqrt Real.pi : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; rw [hpi_s]; field_simp [hs_ne]; ring]
  ring

/-- Uniform Cauchy–Schwarz bound `‖weylHeisenbergKernel g z z'‖ ≤ ‖g‖ ^ 2`. -/
theorem norm_weylHeisenbergKernel_le (g : Lp ℂ 2 (volume : Measure ℝ)) (z z' : ℂ) :
    ‖weylHeisenbergKernel g z z'‖ ≤ ‖g‖ ^ 2 := by
  rw [weylHeisenbergKernel_eq_inner, sq]
  exact (norm_inner_le_norm _ _).trans_eq
    (by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map])

private lemma iteratedDeriv_complex_exp (m : ℕ) : iteratedDeriv m Complex.exp = Complex.exp := by
  rw [iteratedDeriv_eq_iterate]
  induction m with
  | zero => rfl
  | succ n ih => funext z; rw [Function.iterate_succ_apply', ih, Complex.deriv_exp]

private lemma iteratedDeriv_sub_pow_mul_exp_zero (r : ℕ) (w : ℂ) :
    (r.factorial : ℂ)⁻¹ *
      iteratedDeriv r (fun ζ : ℂ ↦ (ζ - w) ^ r * Complex.exp (conj w * ζ)) 0 =
      (((Polynomial.genLaguerre ℝ 0 r).eval (‖w‖ ^ 2) : ℝ) : ℂ) := by
  let f₁ : ℂ → ℂ := fun ζ ↦ (ζ - w) ^ r
  let f₂ : ℂ → ℂ := fun ζ ↦ Complex.exp (conj w * ζ)
  have hf₁ : ContDiffAt ℂ r f₁ 0 := ((contDiff_id.sub contDiff_const).pow r).contDiffAt
  have hf₂ : ContDiffAt ℂ r f₂ 0 :=
    (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  rw [show (fun ζ : ℂ ↦ (ζ - w) ^ r * Complex.exp (conj w * ζ)) = f₁ * f₂ from rfl,
    iteratedDeriv_mul hf₁ hf₂, Finset.mul_sum, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  rw [Polynomial.genLaguerre_def, ← Polynomial.coe_evalRingHom, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub_sub : r - (r - j) = j := Nat.sub_sub_self hj_le
  have hd₁ : iteratedDeriv (r - j) f₁ 0 = ((r.descFactorial (r - j) : ℕ) : ℂ) * (-w) ^ j := by
    have hcomp := congrFun (iteratedDeriv_comp_sub_const (r - j) (fun ζ : ℂ ↦ ζ ^ r) w) 0
    dsimp only [f₁]; rw [hcomp, zero_sub, iteratedDeriv_pow, hsub_sub]
  have hd₂ : iteratedDeriv j f₂ 0 = conj w ^ j := by
    have hcomp := congrFun (iteratedDeriv_comp_const_mul (Complex.contDiff_exp (n := j)) (conj w)) 0
    dsimp only [f₂]; rw [hcomp, iteratedDeriv_complex_exp, mul_zero, Complex.exp_zero, mul_one]
  rw [hsub_sub, hd₁, hd₂, Polynomial.coe_evalRingHom]
  simp only [zero_add, Ring.choose_natCast, Nat.choose_symm hj_le, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_natCast]
  have hfact : (j.factorial : ℂ) * (r.descFactorial (r - j) : ℂ) = (r.factorial : ℂ) := by
    have hn := Nat.factorial_mul_descFactorial (Nat.sub_le r j)
    rw [hsub_sub] at hn; exact_mod_cast hn
  have hw_pow : (-w) ^ j * conj w ^ j = (-1 : ℂ) ^ j * ((‖w‖ : ℂ) ^ 2) ^ j := by
    rw [← mul_pow, neg_mul, Complex.mul_conj', neg_eq_neg_one_mul, mul_pow]
  have hinv_fact : (r.factorial : ℂ)⁻¹ * ((r.descFactorial (r - j) : ℕ) : ℂ) =
      (j.factorial : ℂ)⁻¹ := by
    rw [← hfact]
    field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero, Nat.cast_ne_zero.mpr r.factorial_ne_zero]
  linear_combination ((r.choose j : ℕ) : ℂ) * ((-w) ^ j * conj w ^ j) * hinv_fact +
    ((r.choose j : ℕ) : ℂ) * (j.factorial : ℂ)⁻¹ * hw_pow

private lemma inner_fockMonomial_weylTranslation (r : ℕ) (w : ℂ) :
    ⟪Complex.fockMonomial (1 : ℝ) r,
      Complex.weylTranslation (1 : ℝ) w (Complex.fockMonomial (1 : ℝ) r)⟫_ℂ =
      ((Real.exp (-(‖w‖ ^ 2 / 2)) : ℝ) : ℂ) *
        (((Polynomial.genLaguerre ℝ 0 r).eval (‖w‖ ^ 2) : ℝ) : ℂ) := by
  rw [Complex.BargmannFockSpace.inner_fockMonomial_left, one_pow, one_mul]
  let q : ℂ := ((Real.sqrt (r.factorial : ℝ) : ℝ) : ℂ)
  let c : ℂ := q⁻¹ * ((Real.exp (-(‖w‖ ^ 2 / 2)) : ℝ) : ℂ)
  have hfun : (Complex.weylTranslation (1 : ℝ) w (Complex.fockMonomial (1 : ℝ) r) : ℂ → ℂ) =
      fun ζ : ℂ ↦ c * ((ζ - w) ^ r * Complex.exp (conj w * ζ)) := by
    funext ζ; rw [Complex.weylTranslation_apply, Complex.fockMonomial_apply, one_pow]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, Complex.ofReal_inv]; dsimp only [c, q]
    rw [Complex.ofReal_exp, Complex.exp_sub, div_eq_mul_inv (Complex.exp _), ← Complex.exp_neg,
      show ((1 : ℝ) : ℂ) * conj w * ζ = conj w * ζ by push_cast; ring,
      show -(((1 / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) = ((-(‖w‖ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring]; ring
  have hqq : q⁻¹ / q = (r.factorial : ℂ)⁻¹ := by
    dsimp only [q]; rw [div_eq_mul_inv, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [hfun, iteratedDeriv_const_mul c (by fun_prop),
    show c * iteratedDeriv r (fun ζ : ℂ ↦ (ζ - w) ^ r * Complex.exp (conj w * ζ)) 0 / q =
      ((Real.exp (-(‖w‖ ^ 2 / 2)) : ℝ) : ℂ) * ((q⁻¹ / q) *
        iteratedDeriv r (fun ζ : ℂ ↦ (ζ - w) ^ r * Complex.exp (conj w * ζ)) 0) by
      dsimp only [c]; ring, hqq, iteratedDeriv_sub_pow_mul_exp_zero]

private lemma bargmannTransform_timeFreqShift_scaledHermite (r : ℕ) (z : ℂ) :
    Complex.bargmannTransform
        (Gabor.timeFreqShiftLp z.re (-z.im / Real.pi) (Complex.scaledHermiteHilbertBasis r)) =
      Complex.exp (-(Complex.I * (z.re : ℂ) * (z.im : ℂ))) •
        Complex.weylTranslation (1 : ℝ) z (Complex.fockMonomial (1 : ℝ) r) := by
  rw [Complex.bargmannTransform_timeFreqShiftLp,
    Complex.bargmannTransform_scaledHermiteHilbertBasis_eq_fockMonomial]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show (((Real.pi * z.re * (-z.im / Real.pi) : ℝ) : ℂ) * Complex.I) =
      -(Complex.I * (z.re : ℂ) * (z.im : ℂ)) by
        rw [show Real.pi * z.re * (-z.im / Real.pi) = -(z.re * z.im) by field_simp [hpi_ne]]
        push_cast; ring,
    show (z.re : ℂ) - ((Real.pi * (-z.im / Real.pi) : ℝ) : ℂ) * Complex.I = z by
      rw [show Real.pi * (-z.im / Real.pi) = -z.im by field_simp [hpi_ne],
        Complex.ofReal_neg, neg_mul, sub_neg_eq_add, Complex.re_add_im]]

/-- Exact closed-form evaluation of the Weyl–Heisenberg correlation kernel for `hermiteFunLp r`
(`r ≥ 0`) in terms of the Laguerre polynomial `genLaguerre ℝ 0 r`:
`K_{h_r}(z, z') = exp(i (x y - x' y')) * exp(-(‖z‖² + ‖z'‖²) / 2) * exp(z * conj z') *`
`L_r(‖z - z'‖²)` for `z = x + i y` and `z' = x' + i y'`. -/
theorem weylHeisenbergKernel_hermiteFunLp (r : ℕ) (z z' : ℂ) :
    weylHeisenbergKernel (hermiteFunLp r) z z' =
      Complex.exp (Complex.I * ((z.re * z.im - z'.re * z'.im : ℝ) : ℂ)) *
        ((Real.exp (-(‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (z * conj z') *
        (((Polynomial.genLaguerre ℝ 0 r).eval (‖z - z'‖ ^ 2) : ℝ) : ℂ) := by
  have hs_pos : 0 < (Real.sqrt Real.pi)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hs_ne : (Real.sqrt Real.pi)⁻¹⁻¹ ≠ 0 := inv_ne_zero hs_pos.ne'
  have hdil : ∀ w : ℂ, Gabor.timeFreqShiftLp (w.re / Real.sqrt Real.pi)
      (-w.im / Real.sqrt Real.pi) (hermiteFunLp r) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (Real.sqrt Real.pi)⁻¹⁻¹ hs_ne
        (Gabor.timeFreqShiftLp w.re (-w.im / Real.pi) (Complex.scaledHermiteHilbertBasis r)) :=
    fun w ↦ by
      have hcomm := Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp hs_ne w.re (-w.im / Real.pi)
        (Complex.scaledHermiteHilbertBasis r)
      have h2 : (Real.sqrt Real.pi)⁻¹⁻¹ * (-w.im / Real.pi) = -w.im / Real.sqrt Real.pi := by
        rw [inv_inv]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_pos.ne']
        rw [Real.sq_sqrt Real.pi_pos.le]; ring
      rw [hcomm, show w.re / (Real.sqrt Real.pi)⁻¹⁻¹ = w.re / Real.sqrt Real.pi by rw [inv_inv],
        h2, hermiteFunLp_def, Gabor.dilateLp_def]
  rw [weylHeisenbergKernel_eq_inner, hdil z, hdil z', LinearIsometryEquiv.inner_map_map,
    ← Complex.bargmannTransform.inner_map_map, bargmannTransform_timeFreqShift_scaledHermite,
    bargmannTransform_timeFreqShift_scaledHermite, inner_smul_left, inner_smul_right]
  have hweyl : ⟪Complex.weylTranslation (1 : ℝ) z (Complex.fockMonomial (1 : ℝ) r),
      Complex.weylTranslation (1 : ℝ) z' (Complex.fockMonomial (1 : ℝ) r)⟫_ℂ =
      Complex.exp (Complex.I * (((conj (-z) * z').im : ℝ) : ℂ)) *
        ⟪Complex.fockMonomial (1 : ℝ) r,
          Complex.weylTranslation (1 : ℝ) (z' - z) (Complex.fockMonomial (1 : ℝ) r)⟫_ℂ := by
    rw [← (Complex.weylTranslation (1 : ℝ) (-z)).inner_map_map,
      show Complex.weylTranslation (1 : ℝ) (-z)
          (Complex.weylTranslation (1 : ℝ) z (Complex.fockMonomial (1 : ℝ) r)) =
        Complex.fockMonomial (1 : ℝ) r by
        rw [← Complex.weylTranslation_symm, LinearIsometryEquiv.symm_apply_apply],
      show Complex.weylTranslation (1 : ℝ) (-z)
          (Complex.weylTranslation (1 : ℝ) z' (Complex.fockMonomial (1 : ℝ) r)) =
        Complex.exp (Complex.I * (((conj (-z) * z').im : ℝ) : ℂ)) •
          Complex.weylTranslation (1 : ℝ) (z' - z) (Complex.fockMonomial (1 : ℝ) r) by
        simpa only [Complex.ofReal_one, mul_one, RCLike.star_def, neg_add_eq_sub] using
          Complex.weylTranslation_apply_weylTranslation (α := (1 : ℝ)) (-z) z'
            (Complex.fockMonomial (1 : ℝ) r), inner_smul_right]
  rw [hweyl, inner_fockMonomial_weylTranslation, norm_sub_rev z' z]
  have hchirp : conj (Complex.exp (-(Complex.I * (z.re : ℂ) * (z.im : ℂ)))) *
      Complex.exp (-(Complex.I * (z'.re : ℂ) * (z'.im : ℂ))) =
      Complex.exp (Complex.I * ((z.re * z.im - z'.re * z'.im : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1; push_cast
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hexp_prod : Complex.exp (Complex.I * (((conj (-z) * z').im : ℝ) : ℂ)) *
      ((Real.exp (-(‖z - z'‖ ^ 2 / 2)) : ℝ) : ℂ) =
      ((Real.exp (-(‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (z * conj z') := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [show ‖z - z'‖ ^ 2 = ‖z‖ ^ 2 + ‖z'‖ ^ 2 - 2 * (z * conj z').re by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub],
      show (conj (-z) * z').im = (z * conj z').im by simp [Complex.mul_im]; ring]
    push_cast; linear_combination (by rw [mul_comm Complex.I, Complex.re_add_im] :
      ((z * conj z').re : ℂ) + Complex.I * ((z * conj z').im : ℂ) = z * conj z')
  linear_combination (((Polynomial.genLaguerre ℝ 0 r).eval (‖z - z'‖ ^ 2) : ℝ) : ℂ) *
    (Complex.exp (Complex.I * (((conj (-z) * z').im : ℝ) : ℂ)) *
      ((Real.exp (-(‖z - z'‖ ^ 2 / 2)) : ℝ) : ℂ) * hchirp +
      Complex.exp (Complex.I * ((z.re * z.im - z'.re * z'.im : ℝ) : ℂ)) * hexp_prod)

/-- Specialization of `weylHeisenbergKernel_hermiteFunLp` to the Gaussian window `hermiteFunLp 0`:
`K_{h₀}(z, z') = exp(i (x y - x' y')) * exp(-(‖z‖² + ‖z'‖²) / 2) * exp(z * conj z')`. -/
theorem weylHeisenbergKernel_hermiteFunZero (z z' : ℂ) :
    weylHeisenbergKernel (hermiteFunLp 0) z z' =
      Complex.exp (Complex.I * ((z.re * z.im - z'.re * z'.im : ℝ) : ℂ)) *
        ((Real.exp (-(‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (z * conj z') := by
  rw [weylHeisenbergKernel_hermiteFunLp, Polynomial.genLaguerre_zero, Polynomial.eval_one,
    Complex.ofReal_one, mul_one]

end Papers.arxiv_2210_06721

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Younus Bhat, Aamir Hamid Dar, Didar
   Urynbassarova, Altyn Urynbassarova, "Quadratic phase wave packet transform", arXiv:2202.12942
   (v1), https://arxiv.org/abs/2202.12942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Euclidean
public import PaperLib.Analysis.LinearCanonicalTransform.OneDim
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Sqrt

/-!
# Definitions for Classical, Quadratic-Phase Fourier, and Wavelet Packet Transforms

This module collects the foundational parameter structures, kernels, and pointwise integral
transform definitions for `main.tex` (`arXiv:2202.12942v1`),
*"Quadratic phase wave packet transform"*, by Mohd Younus Bhat, Aamir Hamid Dar, Didar
Urynbassarova, and Altyn Urynbassarova, formalized under standard Lean axioms.

## Main declarations

* Classical and wavelet transforms: `paperFourier`, `dilateWavelet`, `unscaledDilateWavelet`,
  `cwtFun`, `wftFun`, `wft`, `wptFun`.
* QPFT parameter tuple and specializations: `QPFTParam`, `QPFTParam.neg`,
  `QPFTParam.reflectParam`, `QPFTParam.fourier`, `QPFTParam.lct`, `QPFTParam.frft`,
  `QPFTParam.fresnel`, `QPFTParam.classicalWPT`.
* QPFT normalization, kernel, and transforms: `qpftConst`, `norm_qpftConst`,
  `qpftConst_ne_zero`, `qpftConst_mul_star`, `qpftConst_sq`, `star_qpftConst`,
  `qpftConst_eq_mul_lctPhaseFactor`, `qpftKernel`, `norm_qpftKernel`, `star_qpftKernel`, `qpftFun`,
  `qpftInvFun`, `qpftConv`.
* Quadratic-phase wavelets and continuous transform: `qpwFun`, `cqpwtFun`.
* Quadratic-phase wave packet transform (QP-WPT) pointwise transforms and atoms: `qpwptFun`,
  `qpwptAtom`.

## Source correspondence

Corresponds to Section 2 (`\label{sec 2}`) and the core definitions of Section 3 (`\label{sec 3}`)
of `main.tex` (`arXiv:2202.12942v1`):

* `\eqref{ft}`: `paperFourier`, `paperFourier_def`, `paperFourier_apply`.
* `\eqref{cwt}`: `dilateWavelet`, `cwtFun`, `cwtFun_def`, `cwtFun_apply`.
* `\eqref{wft}`: `wftFun`, `wftFun_def`, `wftFun_apply`, `wft`, `wft_def`, `wft_apply`.
* `\eqref{wpt}`, `\label{lem11}`: `wptFun`, `unscaledDilateWavelet`.
* `\label{qpft}` (`\eqref{eqnqpft}`, `\eqref{eqnker}`): `QPFTParam`, `qpftConst`, `qpftKernel`,
  `qpftFun`.
* `\label{thinvqpft}` (`\eqref{eqninvqpft}`): `qpftInvFun`.
* `\label{nth3}` (`\eqref{convdef}`): `qpftConv`.
* `\eqref{cqpwt}`, `\label{psi}`: `qpwFun`, `cqpwtFun`.
* `\label{def qpwpt}` (`\eqref{eqn qpwpt}`, `\eqref{eqn2 qpwpt}`, Remark on specializations):
  `qpwptFun`, `qpwptAtom`, `QPFTParam.lct`, `QPFTParam.frft`, `QPFTParam.fresnel`,
  `QPFTParam.classicalWPT`.

See `README.md#formalization-notes` for full details on Eq. (2.7), Eq. (2.4), and
the normalization of `ψ_α` in Eq. (2.5) and Definition 3.1.
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_I_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma cpow_ofReal_mul_inv_two {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ (2⁻¹ : ℂ) = ((Real.sqrt r : ℝ) : ℂ) * z ^ (2⁻¹ : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hz),
    Complex.log_ofReal_mul hr hz, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hz]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma cpow_I_inv_two :
    Complex.I ^ (2⁻¹ : ℂ) = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log, Complex.norm_I, Real.log_one,
    Complex.ofReal_zero, zero_add, Complex.arg_I]
  congr 1; push_cast; ring

private lemma cpow_neg_I_inv_two :
    (-Complex.I) ^ (2⁻¹ : ℂ) = Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log, norm_neg,
    Complex.norm_I, Real.log_one, Complex.ofReal_zero, zero_add, Complex.arg_neg_I]
  congr 1; push_cast; ring

/-! ### Classical Transforms and Dilation Scaling -/

/-- Unitary angular-frequency Fourier transform `(2π)^{-1/2} ∫ f(t) exp(-i t ξ) dt`. -/
def paperFourier (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    ∫ t : ℝ, f t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))

/-- Definitional unfolding of `paperFourier`. -/
theorem paperFourier_def (f : ℝ → ℂ) (ξ : ℝ) :
    paperFourier f ξ = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ t : ℝ, f t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) := by rfl

/-- Pointwise evaluation of `paperFourier`. -/
@[simp, grind =]
theorem paperFourier_apply (f : ℝ → ℂ) (ξ : ℝ) :
    paperFourier f ξ = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ t : ℝ, f t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) := by rfl

/-- `L²`-normalized wavelet dilation `t ↦ α^{-1/2} ψ(t / α)`. -/
def dilateWavelet (α : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ := ((Real.sqrt α)⁻¹ : ℂ) * ψ (t / α)

/-- Definitional unfolding of `dilateWavelet`. -/
theorem dilateWavelet_def (α : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    dilateWavelet α ψ t = ((Real.sqrt α)⁻¹ : ℂ) * ψ (t / α) := by rfl

/-- Pointwise evaluation of `dilateWavelet`. -/
@[simp, grind =]
theorem dilateWavelet_apply (α : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    dilateWavelet α ψ t = ((Real.sqrt α)⁻¹ : ℂ) * ψ (t / α) := by rfl

/-- Unscaled wavelet dilation `t ↦ ψ(t / α)`. -/
def unscaledDilateWavelet (α : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ := ψ (t / α)

/-- Definitional unfolding of `unscaledDilateWavelet`. -/
theorem unscaledDilateWavelet_def (α : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    unscaledDilateWavelet α ψ t = ψ (t / α) := by rfl

/-- Pointwise evaluation of `unscaledDilateWavelet`. -/
@[simp, grind =]
theorem unscaledDilateWavelet_apply (α : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    unscaledDilateWavelet α ψ t = ψ (t / α) := by rfl

/-- Continuous wavelet transform `CWT_f(β, α) = α^{-1/2} ∫ f(t) star(ψ((t - β) / α)) dt`. -/
def cwtFun (ψ f : ℝ → ℂ) (β α : ℝ) : ℂ :=
  ((Real.sqrt α)⁻¹ : ℂ) * ∫ t : ℝ, f t * star (ψ ((t - β) / α))

/-- Definitional unfolding of `cwtFun`. -/
theorem cwtFun_def (ψ f : ℝ → ℂ) (β α : ℝ) :
    cwtFun ψ f β α = ((Real.sqrt α)⁻¹ : ℂ) * ∫ t : ℝ, f t * star (ψ ((t - β) / α)) := by rfl

/-- Pointwise evaluation of `cwtFun`. -/
@[simp, grind =]
theorem cwtFun_apply (ψ f : ℝ → ℂ) (β α : ℝ) :
    cwtFun ψ f β α = ((Real.sqrt α)⁻¹ : ℂ) * ∫ t : ℝ, f t * star (ψ ((t - β) / α)) := by rfl

/-- Pointwise windowed Fourier transform `∫ f(t) star(φ(t - β)) exp(-i ξ t) dt`. -/
def wftFun (φ f : ℝ → ℂ) (ξ β : ℝ) : ℂ :=
  ∫ t : ℝ, f t * star (φ (t - β)) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))

/-- Definitional unfolding of `wftFun`. -/
theorem wftFun_def (φ f : ℝ → ℂ) (ξ β : ℝ) :
    wftFun φ f ξ β =
      ∫ t : ℝ, f t * star (φ (t - β)) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by rfl

/-- Pointwise evaluation of `wftFun`. -/
@[simp, grind =]
theorem wftFun_apply (φ f : ℝ → ℂ) (ξ β : ℝ) :
    wftFun φ f ξ β =
      ∫ t : ℝ, f t * star (φ (t - β)) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by rfl

/-- Hilbert-space windowed Fourier transform on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def wft (φ f : Lp ℂ 2 (volume : Measure ℝ)) (ξ β : ℝ) : ℂ :=
  Gabor.Euclidean.stft φ f β (ξ / (2 * Real.pi))

/-- Definitional unfolding of `wft`. -/
theorem wft_def (φ f : Lp ℂ 2 (volume : Measure ℝ)) (ξ β : ℝ) :
    wft φ f ξ β = Gabor.Euclidean.stft φ f β (ξ / (2 * Real.pi)) := by rfl

/-- Pointwise evaluation of `wft`. -/
@[simp, grind =]
theorem wft_apply (φ f : Lp ℂ 2 (volume : Measure ℝ)) (ξ β : ℝ) :
    wft φ f ξ β = Gabor.Euclidean.stft φ f β (ξ / (2 * Real.pi)) := by rfl

/-- Classical wave packet transform `(2π α)^{-1/2} ∫ f(t) star(ψ((t - β) / α)) exp(-i ξ t) dt`.
-/
def wptFun (ψ f : ℝ → ℂ) (ξ β α : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi * α))⁻¹ : ℂ) *
    ∫ t : ℝ, f t * star (ψ ((t - β) / α)) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))

/-- Definitional unfolding of `wptFun`. -/
theorem wptFun_def (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    wptFun ψ f ξ β α = ((Real.sqrt (2 * Real.pi * α))⁻¹ : ℂ) *
      ∫ t : ℝ, f t * star (ψ ((t - β) / α)) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  rfl

/-- Pointwise evaluation of `wptFun`. -/
@[simp, grind =]
theorem wptFun_apply (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    wptFun ψ f ξ β α = ((Real.sqrt (2 * Real.pi * α))⁻¹ : ℂ) *
      ∫ t : ℝ, f t * star (ψ ((t - β) / α)) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  rfl

/-! ### Quadratic-Phase Fourier Transform Parameters and Kernel -/

/-- Parameter tuple `μ = (a, b, c, d, e) ∈ ℝ⁵` with `b ≠ 0` for the quadratic-phase Fourier
transform. -/
@[ext]
structure QPFTParam where
  /-- Quadratic time coefficient `a`. -/
  a : ℝ
  /-- Bilinear time-frequency coupling coefficient `b`. -/
  b : ℝ
  /-- Quadratic frequency coefficient `c`. -/
  c : ℝ
  /-- Linear time coefficient `d`. -/
  d : ℝ
  /-- Linear frequency coefficient `e`. -/
  e : ℝ
  /-- Non-degeneracy condition `b ≠ 0`. -/
  hb : b ≠ 0

/-- Negated parameter tuple `-μ = (-a, -b, -c, -d, -e)`. -/
def QPFTParam.neg (μ : QPFTParam) : QPFTParam where
  a := -μ.a
  b := -μ.b
  c := -μ.c
  d := -μ.d
  e := -μ.e
  hb := neg_ne_zero.mpr μ.hb

@[simp] theorem QPFTParam.neg_a (μ : QPFTParam) : μ.neg.a = -μ.a := by rfl
@[simp] theorem QPFTParam.neg_b (μ : QPFTParam) : μ.neg.b = -μ.b := by rfl
@[simp] theorem QPFTParam.neg_c (μ : QPFTParam) : μ.neg.c = -μ.c := by rfl
@[simp] theorem QPFTParam.neg_d (μ : QPFTParam) : μ.neg.d = -μ.d := by rfl
@[simp] theorem QPFTParam.neg_e (μ : QPFTParam) : μ.neg.e = -μ.e := by rfl

@[simp] theorem QPFTParam.neg_neg (μ : QPFTParam) : μ.neg.neg = μ := by
  ext <;> simp

/-- Reflected parameter tuple `μ' = (a, b, c, -d, -e)` used in the spatial reflection law. -/
def QPFTParam.reflectParam (μ : QPFTParam) : QPFTParam where
  a := μ.a
  b := μ.b
  c := μ.c
  d := -μ.d
  e := -μ.e
  hb := μ.hb

@[simp] theorem QPFTParam.reflectParam_a (μ : QPFTParam) : μ.reflectParam.a = μ.a := by rfl
@[simp] theorem QPFTParam.reflectParam_b (μ : QPFTParam) : μ.reflectParam.b = μ.b := by rfl
@[simp] theorem QPFTParam.reflectParam_c (μ : QPFTParam) : μ.reflectParam.c = μ.c := by rfl
@[simp] theorem QPFTParam.reflectParam_d (μ : QPFTParam) : μ.reflectParam.d = -μ.d := by rfl
@[simp] theorem QPFTParam.reflectParam_e (μ : QPFTParam) : μ.reflectParam.e = -μ.e := by rfl

@[simp] theorem QPFTParam.reflectParam_reflectParam (μ : QPFTParam) :
    μ.reflectParam.reflectParam = μ := by ext <;> simp

/-- Benchmark Fourier parameter tuple `(0, -1, 0, 0, 0)`. -/
def QPFTParam.fourier : QPFTParam where
  a := 0
  b := -1
  c := 0
  d := 0
  e := 0
  hb := by norm_num

@[simp] theorem QPFTParam.fourier_a : QPFTParam.fourier.a = 0 := by rfl
@[simp] theorem QPFTParam.fourier_b : QPFTParam.fourier.b = -1 := by rfl
@[simp] theorem QPFTParam.fourier_c : QPFTParam.fourier.c = 0 := by rfl
@[simp] theorem QPFTParam.fourier_d : QPFTParam.fourier.d = 0 := by rfl
@[simp] theorem QPFTParam.fourier_e : QPFTParam.fourier.e = 0 := by rfl

/-- Linear canonical parameter tuple `(a / (2b), -1 / b, c / (2b), 0, 0)` for `b ≠ 0`. -/
def QPFTParam.lct (a b c : ℝ) (hb : b ≠ 0) : QPFTParam where
  a := a / (2 * b)
  b := -1 / b
  c := c / (2 * b)
  d := 0
  e := 0
  hb := div_ne_zero (by norm_num) hb

@[simp] theorem QPFTParam.lct_a (a b c : ℝ) (hb : b ≠ 0) :
    (QPFTParam.lct a b c hb).a = a / (2 * b) := by rfl
@[simp] theorem QPFTParam.lct_b (a b c : ℝ) (hb : b ≠ 0) :
    (QPFTParam.lct a b c hb).b = -1 / b := by rfl
@[simp] theorem QPFTParam.lct_c (a b c : ℝ) (hb : b ≠ 0) :
    (QPFTParam.lct a b c hb).c = c / (2 * b) := by rfl
@[simp] theorem QPFTParam.lct_d (a b c : ℝ) (hb : b ≠ 0) :
    (QPFTParam.lct a b c hb).d = 0 := by rfl
@[simp] theorem QPFTParam.lct_e (a b c : ℝ) (hb : b ≠ 0) :
    (QPFTParam.lct a b c hb).e = 0 := by rfl

/-- Fractional parameter tuple `(cot θ, -(sin θ)⁻¹, cot θ, 0, 0)` for `sin θ ≠ 0`. -/
def QPFTParam.frft (θ : ℝ) (hsin : Real.sin θ ≠ 0) : QPFTParam where
  a := Real.cot θ
  b := -(Real.sin θ)⁻¹
  c := Real.cot θ
  d := 0
  e := 0
  hb := neg_ne_zero.mpr (inv_ne_zero hsin)

@[simp] theorem QPFTParam.frft_a (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (QPFTParam.frft θ hsin).a = Real.cot θ := by rfl
@[simp] theorem QPFTParam.frft_b (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (QPFTParam.frft θ hsin).b = -(Real.sin θ)⁻¹ := by rfl
@[simp] theorem QPFTParam.frft_c (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (QPFTParam.frft θ hsin).c = Real.cot θ := by rfl
@[simp] theorem QPFTParam.frft_d (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (QPFTParam.frft θ hsin).d = 0 := by rfl
@[simp] theorem QPFTParam.frft_e (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (QPFTParam.frft θ hsin).e = 0 := by rfl

/-- Fresnel parameter tuple `(1, b, 0, 1, 0)` for `b ≠ 0`. -/
def QPFTParam.fresnel (b : ℝ) (hb : b ≠ 0) : QPFTParam where
  a := 1
  b := b
  c := 0
  d := 1
  e := 0
  hb := hb

@[simp] theorem QPFTParam.fresnel_a (b : ℝ) (hb : b ≠ 0) : (QPFTParam.fresnel b hb).a = 1 := by rfl
@[simp] theorem QPFTParam.fresnel_b (b : ℝ) (hb : b ≠ 0) : (QPFTParam.fresnel b hb).b = b := by rfl
@[simp] theorem QPFTParam.fresnel_c (b : ℝ) (hb : b ≠ 0) : (QPFTParam.fresnel b hb).c = 0 := by rfl
@[simp] theorem QPFTParam.fresnel_d (b : ℝ) (hb : b ≠ 0) : (QPFTParam.fresnel b hb).d = 1 := by rfl
@[simp] theorem QPFTParam.fresnel_e (b : ℝ) (hb : b ≠ 0) : (QPFTParam.fresnel b hb).e = 0 := by rfl

/-- Specialization parameter tuple `(0, -1, 1, 0, 0)` from the paper's remarks. -/
def QPFTParam.classicalWPT : QPFTParam where
  a := 0
  b := -1
  c := 1
  d := 0
  e := 0
  hb := by norm_num

@[simp] theorem QPFTParam.classicalWPT_a : QPFTParam.classicalWPT.a = 0 := by rfl
@[simp] theorem QPFTParam.classicalWPT_b : QPFTParam.classicalWPT.b = -1 := by rfl
@[simp] theorem QPFTParam.classicalWPT_c : QPFTParam.classicalWPT.c = 1 := by rfl
@[simp] theorem QPFTParam.classicalWPT_d : QPFTParam.classicalWPT.d = 0 := by rfl
@[simp] theorem QPFTParam.classicalWPT_e : QPFTParam.classicalWPT.e = 0 := by rfl

/-- Principal-branch normalization constant `√(b / (2π i))` for the QPFT kernel. -/
def qpftConst (b : ℝ) : ℂ := Complex.sqrt ((b : ℂ) / (2 * Real.pi * Complex.I))

/-- Definitional unfolding of `qpftConst`. -/
theorem qpftConst_def (b : ℝ) :
    qpftConst b = Complex.sqrt ((b : ℂ) / (2 * Real.pi * Complex.I)) := by rfl

/-- Decomposition of `qpftConst b` into modulus `√(|b| / (2π))` and `MeasureTheory.lctPhaseFactor b`
for `b ≠ 0`. -/
theorem qpftConst_eq_mul_lctPhaseFactor {b : ℝ} (hb : b ≠ 0) :
    qpftConst b =
      ((Real.sqrt (|b| / (2 * Real.pi)) : ℝ) : ℂ) * MeasureTheory.lctPhaseFactor b := by
  rw [qpftConst_def, Complex.sqrt]
  rcases lt_trichotomy b 0 with hlt | rfl | hgt
  · have hpos : 0 < (-b) / (2 * Real.pi) := div_pos (neg_pos.mpr hlt) Real.two_pi_pos
    have hrew : (b : ℂ) / (2 * Real.pi * Complex.I) =
        ((((-b) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
      push_cast; rw [div_mul_eq_div_mul_one_div, one_div, Complex.inv_I]; ring
    rw [hrew, cpow_ofReal_mul_inv_two hpos Complex.I_ne_zero, cpow_I_inv_two,
      MeasureTheory.lctPhaseFactor_of_neg hlt, abs_of_neg hlt]
  · exact absurd rfl hb
  · have hpos : 0 < b / (2 * Real.pi) := div_pos hgt Real.two_pi_pos
    have hrew : (b : ℂ) / (2 * Real.pi * Complex.I) =
        (((b / (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I)) := by
      push_cast; rw [div_mul_eq_div_mul_one_div, one_div, Complex.inv_I]
    rw [hrew, cpow_ofReal_mul_inv_two hpos (neg_ne_zero.mpr Complex.I_ne_zero),
      cpow_neg_I_inv_two, MeasureTheory.lctPhaseFactor_of_pos hgt, abs_of_pos hgt]

/-- Modulus of `qpftConst b`: `‖qpftConst b‖ = √(|b| / (2π))`. -/
theorem norm_qpftConst (b : ℝ) : ‖qpftConst b‖ = Real.sqrt (|b| / (2 * Real.pi)) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [qpftConst_def]
  · rw [qpftConst_eq_mul_lctPhaseFactor hb, norm_mul, MeasureTheory.norm_lctPhaseFactor hb,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Nonvanishing of `qpftConst b` for `b ≠ 0`. -/
theorem qpftConst_ne_zero {b : ℝ} (hb : b ≠ 0) : qpftConst b ≠ 0 := by
  rw [qpftConst_eq_mul_lctPhaseFactor hb]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hb) Real.two_pi_pos)).ne')
    (MeasureTheory.lctPhaseFactor_ne_zero hb)

/-- Product of `qpftConst b` with its conjugate equals `|b| / (2π)`. -/
theorem qpftConst_mul_star (b : ℝ) :
    qpftConst b * star (qpftConst b) = ((|b| / (2 * Real.pi) : ℝ) : ℂ) := by
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_qpftConst,
    Real.sq_sqrt (div_nonneg (abs_nonneg b) Real.two_pi_pos.le)]

/-- Square of `qpftConst b` equals `b / (2π i)`. -/
theorem qpftConst_sq (b : ℝ) : qpftConst b ^ 2 = (b : ℂ) / (2 * Real.pi * Complex.I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rcases lt_trichotomy b 0 with hlt | rfl | hgt
  · have hb : b ≠ 0 := hlt.ne
    rw [qpftConst_eq_mul_lctPhaseFactor hb, mul_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (div_nonneg (abs_nonneg b) Real.two_pi_pos.le),
      MeasureTheory.lctPhaseFactor_of_neg hlt, abs_of_neg hlt, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
        (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
    push_cast; field_simp [hpi, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  · simp [qpftConst_def]
  · have hb : b ≠ 0 := hgt.ne'
    rw [qpftConst_eq_mul_lctPhaseFactor hb, mul_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (div_nonneg (abs_nonneg b) Real.two_pi_pos.le),
      MeasureTheory.lctPhaseFactor_of_pos hgt, abs_of_pos hgt, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
        -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    push_cast; field_simp [hpi, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- Complex conjugation negates the parameter in `qpftConst`: `star (qpftConst b) = qpftConst (-b)`.
-/
theorem star_qpftConst (b : ℝ) : star (qpftConst b) = qpftConst (-b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [qpftConst_def]
  · rw [qpftConst_eq_mul_lctPhaseFactor hb,
      qpftConst_eq_mul_lctPhaseFactor (neg_ne_zero.mpr hb), star_mul', Complex.star_def,
      Complex.conj_ofReal, abs_neg]
    congr 1
    rw [MeasureTheory.lctPhaseFactor_eq_exp_sign hb,
      MeasureTheory.lctPhaseFactor_eq_exp_sign (neg_ne_zero.mpr hb), Real.sign_neg,
      ← Complex.exp_conj]
    congr 1; simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- Quadratic-phase Fourier kernel
`K_μ(t, ξ) = √(b / (2π i)) * exp(i(a t² + b t ξ + c ξ² + d t + e ξ))`. -/
def qpftKernel (μ : QPFTParam) (t ξ : ℝ) : ℂ :=
  qpftConst μ.b * Complex.exp
    (Complex.I * ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ))

/-- Definitional unfolding of `qpftKernel`. -/
theorem qpftKernel_def (μ : QPFTParam) (t ξ : ℝ) :
    qpftKernel μ t ξ = qpftConst μ.b * Complex.exp
      (Complex.I * ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by
  rfl

/-- Pointwise evaluation of `qpftKernel`. -/
@[simp, grind =]
theorem qpftKernel_apply (μ : QPFTParam) (t ξ : ℝ) :
    qpftKernel μ t ξ = qpftConst μ.b * Complex.exp
      (Complex.I * ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by
  rfl

/-- Modulus of `qpftKernel`: `‖qpftKernel μ t ξ‖ = √(|μ.b| / (2π))`. -/
theorem norm_qpftKernel (μ : QPFTParam) (t ξ : ℝ) :
    ‖qpftKernel μ t ξ‖ = Real.sqrt (|μ.b| / (2 * Real.pi)) := by
  rw [qpftKernel_def, norm_mul, norm_qpftConst, norm_exp_I_ofReal, mul_one]

/-- Complex conjugate of `qpftKernel μ t ξ`. -/
theorem star_qpftKernel (μ : QPFTParam) (t ξ : ℝ) :
    star (qpftKernel μ t ξ) = qpftConst (-μ.b) * Complex.exp
      (-Complex.I * ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by
  rw [qpftKernel_def, star_mul', star_qpftConst, star_exp_I_ofReal, mul_comm]

/-! ### QPFT, Quadratic-Phase Convolution, Wavelets, and QP-WPT Definitions -/

/-- Pointwise quadratic-phase Fourier transform `Q_μ[f](ξ) = ∫ f(t) K_μ(t, ξ) dt`. -/
def qpftFun (μ : QPFTParam) (f : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ t : ℝ, f t * qpftKernel μ t ξ

/-- Definitional unfolding of `qpftFun`. -/
theorem qpftFun_def (μ : QPFTParam) (f : ℝ → ℂ) (ξ : ℝ) :
    qpftFun μ f ξ = ∫ t : ℝ, f t * qpftKernel μ t ξ := by rfl

/-- Pointwise evaluation of `qpftFun`. -/
@[simp, grind =]
theorem qpftFun_apply (μ : QPFTParam) (f : ℝ → ℂ) (ξ : ℝ) :
    qpftFun μ f ξ = ∫ t : ℝ, f t * qpftKernel μ t ξ := by rfl

/-- Pointwise inverse quadratic-phase Fourier integral `∫ F(ξ) star(K_μ(t, ξ)) dξ`. -/
def qpftInvFun (μ : QPFTParam) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ ξ : ℝ, F ξ * star (qpftKernel μ t ξ)

/-- Definitional unfolding of `qpftInvFun`. -/
theorem qpftInvFun_def (μ : QPFTParam) (F : ℝ → ℂ) (t : ℝ) :
    qpftInvFun μ F t = ∫ ξ : ℝ, F ξ * star (qpftKernel μ t ξ) := by rfl

/-- Pointwise evaluation of `qpftInvFun`. -/
@[simp, grind =]
theorem qpftInvFun_apply (μ : QPFTParam) (F : ℝ → ℂ) (t : ℝ) :
    qpftInvFun μ F t = ∫ ξ : ℝ, F ξ * star (qpftKernel μ t ξ) := by rfl

/-- Quadratic-phase convolution `(f ∗_μ g)(t) = ∫ f(z) g(t - z) exp(-i(a(t² - z²) + d(t - z))) dz`.
-/
def qpftConv (μ : QPFTParam) (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ z : ℝ, f z * g (t - z) *
    Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - z ^ 2) + μ.d * (t - z) : ℝ) : ℂ))

/-- Definitional unfolding of `qpftConv`. -/
theorem qpftConv_def (μ : QPFTParam) (f g : ℝ → ℂ) (t : ℝ) :
    qpftConv μ f g t = ∫ z : ℝ, f z * g (t - z) *
      Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - z ^ 2) + μ.d * (t - z) : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `qpftConv`. -/
@[simp, grind =]
theorem qpftConv_apply (μ : QPFTParam) (f g : ℝ → ℂ) (t : ℝ) :
    qpftConv μ f g t = ∫ z : ℝ, f z * g (t - z) *
      Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - z ^ 2) + μ.d * (t - z) : ℝ) : ℂ)) := by rfl

/-- Quadratic-phase wavelet
`ψ^μ_{β, α}(t) = α^{-1/2} ψ((t - β) / α) exp(-i(a(t² - β²) + d(t - β)))`. -/
def qpwFun (μ : QPFTParam) (ψ : ℝ → ℂ) (β α : ℝ) (t : ℝ) : ℂ :=
  dilateWavelet α ψ (t - β) *
    Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β) : ℝ) : ℂ))

/-- Definitional unfolding of `qpwFun`. -/
theorem qpwFun_def (μ : QPFTParam) (ψ : ℝ → ℂ) (β α : ℝ) (t : ℝ) :
    qpwFun μ ψ β α t = dilateWavelet α ψ (t - β) *
      Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β) : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `qpwFun`. -/
@[simp, grind =]
theorem qpwFun_apply (μ : QPFTParam) (ψ : ℝ → ℂ) (β α : ℝ) (t : ℝ) :
    qpwFun μ ψ β α t = dilateWavelet α ψ (t - β) *
      Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β) : ℝ) : ℂ)) := by rfl

/-- Continuous quadratic-phase wavelet transform
`CQPWT_f(β, α) = √(b / (2π i)) ∫ f(t) star(ψ^μ_{β, α}(t)) dt`. -/
def cqpwtFun (μ : QPFTParam) (ψ f : ℝ → ℂ) (β α : ℝ) : ℂ :=
  qpftConst μ.b * ∫ t : ℝ, f t * star (qpwFun μ ψ β α t)

/-- Definitional unfolding of `cqpwtFun`. -/
theorem cqpwtFun_def (μ : QPFTParam) (ψ f : ℝ → ℂ) (β α : ℝ) :
    cqpwtFun μ ψ f β α = qpftConst μ.b * ∫ t : ℝ, f t * star (qpwFun μ ψ β α t) := by rfl

/-- Pointwise evaluation of `cqpwtFun`. -/
@[simp, grind =]
theorem cqpwtFun_apply (μ : QPFTParam) (ψ f : ℝ → ℂ) (β α : ℝ) :
    cqpwtFun μ ψ f β α = qpftConst μ.b * ∫ t : ℝ, f t * star (qpwFun μ ψ β α t) := by rfl

/-- Pointwise quadratic-phase wave packet transform
`W^μ_f(ξ, β, α) = ∫ f(t) star(ψ^μ_{β, α}(t)) K_μ(t, ξ) dt`. -/
def qpwptFun (μ : QPFTParam) (ψ f : ℝ → ℂ) (ξ β α : ℝ) : ℂ :=
  ∫ t : ℝ, f t * star (qpwFun μ ψ β α t) * qpftKernel μ t ξ

/-- Definitional unfolding of `qpwptFun`. -/
theorem qpwptFun_def (μ : QPFTParam) (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    qpwptFun μ ψ f ξ β α = ∫ t : ℝ, f t * star (qpwFun μ ψ β α t) * qpftKernel μ t ξ := by rfl

/-- Pointwise evaluation of `qpwptFun`. -/
@[simp, grind =]
theorem qpwptFun_apply (μ : QPFTParam) (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    qpwptFun μ ψ f ξ β α = ∫ t : ℝ, f t * star (qpwFun μ ψ β α t) * qpftKernel μ t ξ := by rfl

/-- Quadratic-phase wave packet atom `ψ^μ_{ξ, β, α}(t) = star(K_μ(t, ξ)) * qpwFun μ ψ β α t`. -/
def qpwptAtom (μ : QPFTParam) (ψ : ℝ → ℂ) (ξ β α : ℝ) (t : ℝ) : ℂ :=
  star (qpftConst μ.b) *
    Complex.exp (-Complex.I *
      ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ +
        (μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β)) : ℝ) : ℂ)) *
    dilateWavelet α ψ (t - β)

/-- Definitional unfolding of `qpwptAtom`. -/
theorem qpwptAtom_def (μ : QPFTParam) (ψ : ℝ → ℂ) (ξ β α : ℝ) (t : ℝ) :
    qpwptAtom μ ψ ξ β α t = star (qpftConst μ.b) *
      Complex.exp (-Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ +
          (μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β)) : ℝ) : ℂ)) *
      dilateWavelet α ψ (t - β) := by rfl

/-- Pointwise evaluation of `qpwptAtom`. -/
@[simp, grind =]
theorem qpwptAtom_apply (μ : QPFTParam) (ψ : ℝ → ℂ) (ξ β α : ℝ) (t : ℝ) :
    qpwptAtom μ ψ ξ β α t = star (qpftConst μ.b) *
      Complex.exp (-Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ +
          (μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β)) : ℝ) : ℂ)) *
      dilateWavelet α ψ (t - β) := by rfl

end

end Papers.arxiv_2202_12942

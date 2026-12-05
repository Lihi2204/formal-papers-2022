module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manfred Marvin Marchione and Enzo Orsingher, "Pseudoprocesses related to higher-order equations
of vibrations of rods", arXiv:2212.06913 (v1), https://arxiv.org/abs/2212.06913. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2212_06913.FractionalAiry
public import Papers.arxiv_2212_06913.FresnelKernelCalculus
public import Papers.arxiv_2212_06913.RieszFourier

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fresnel Fourier Multipliers, Abel Inversion, and Fractional Cauchy Problems

Formalizes the Fourier characteristic multipliers $\widehat{u}_{2\alpha}(\gamma, t)$ and
$\widehat{u}_{2\alpha, p}(\gamma, t)$ of the symmetric and asymmetric Fresnel pseudoprocesses,
proves their Fourier-space second-order ordinary differential equations, establishes the
Abel-damped Fourier inversion limits
$$\lim_{\varepsilon \to 0^+} \frac{1}{2\pi} \int_{-\infty}^{+\infty}
  e^{-\varepsilon |\gamma|^\alpha t} \cos(|\gamma|^\alpha t) \cos(\gamma x)\,\mathrm{d}\gamma =
  u_{2\alpha}(x, t)$$
and
$$\lim_{\varepsilon \to 0^+} u_{2\alpha, p}^{(\varepsilon)}(x, t) = u_{2\alpha, p}(x, t)$$
connecting the oscillatory Fourier integrals to the generalized Airy kernels
`symmetricFractionalAiryKernel` and `asymmetricFractionalAiryKernel`, and proves the
distributional Schwartz-space Cauchy problems for both the space-fractional Riesz PDE
$$\frac{\partial^2 u_{2\alpha, p}}{\partial t^2} =
  \frac{\partial^{2\alpha} u_{2\alpha, p}}{\partial |x|^{2\alpha}}, \qquad
  u_{2\alpha, p}(\cdot, 0) = \delta_0,$$
and the integer-order rod equation $\partial_t^2 u_{2n} = (-1)^{n+1} \partial_x^{2n} u_{2n}$
with $\partial_t u_{2n}(\cdot, 0) = 0$.

## Main declarations

- `Papers.arxiv_2212_06913.symmetricFresnelCharFun`,
  `Papers.arxiv_2212_06913.symmetricFresnelCharFun_eq_half_cexp`,
  `Papers.arxiv_2212_06913.asymmetricFresnelCharFun`,
  `Papers.arxiv_2212_06913.asymmetricFresnelCharFun_half`,
  `Papers.arxiv_2212_06913.norm_asymmetricFresnelCharFun_le`,
  `Papers.arxiv_2212_06913.hasDerivAt_asymmetricFresnelCharFun`,
  `Papers.arxiv_2212_06913.hasDerivAt_snd_asymmetricFresnelCharFun`: symmetric and asymmetric
  Fresnel Fourier multipliers and their Fourier-space second-order Cauchy ODEs.
- `Papers.arxiv_2212_06913.abelSymmetricFresnelKernel`,
  `Papers.arxiv_2212_06913.abelSymmetricFresnelKernel_eq_airy_damped`,
  `Papers.arxiv_2212_06913.tendsto_abelSymmetricFresnelKernel`,
  `Papers.arxiv_2212_06913.abelAsymmetricFresnelKernel`,
  `Papers.arxiv_2212_06913.tendsto_abelAsymmetricFresnelKernel`: Abel-damped Fourier inversion
  and convergence to `symmetricFractionalAiryKernel` and `asymmetricFractionalAiryKernel` as
  $\varepsilon \to 0^+$.
- `Papers.arxiv_2212_06913.fresnelSchwartzPairing`,
  `Papers.arxiv_2212_06913.symmetricFresnelSchwartzPairing`,
  `Papers.arxiv_2212_06913.tendsto_integral_abelSymmetricFresnelKernel_mul`,
  `Papers.arxiv_2212_06913.fresnelSchwartzPairing_zero_time`,
  `Papers.arxiv_2212_06913.hasDerivAt_symmetricFresnelSchwartzPairing_zero`,
  `Papers.arxiv_2212_06913.hasDerivAt_snd_fresnelSchwartzPairing_rieszWeylDeriv`,
  `Papers.arxiv_2212_06913.hasDerivAt_snd_symmetricFresnelSchwartzPairing_even_nat`: tempered
  distribution pairing, Abel spatial limit, Dirac and zero-velocity initial conditions, and
  Schwartz-space solutions to Theorems 1 and 3 and Section 5.

## Source correspondence

* `MarchioneOrsingherManuscript.tex` (`arXiv:2212.06913v1`,
  compiled text before `\end{document}`):
  - Section 1, Eq. (7), Eq. (10),
    Eq. (11): `abelSymmetricFresnelKernel`,
    `tendsto_abelSymmetricFresnelKernel`, `abelAsymmetricFresnelKernel`,
    `tendsto_abelAsymmetricFresnelKernel`.
  - Section 2, Eqs. (16)–(18):
    `odd_natCast_neg_one_pow`, `even_natCast_neg_one_pow`.
  - Section 2, Theorem 1 and Eq. (20):
    `symmetricFresnelCharFun_eq_half_cexp`, `hasDerivAt_snd_asymmetricFresnelCharFun`,
    `hasDerivAt_snd_symmetricFresnelSchwartzPairing_even_nat`.
  - Section 3, Theorem 3 and Eq. (31):
    `hasDerivAt_snd_fresnelSchwartzPairing_rieszWeylDeriv`, `fresnelSchwartzPairing_zero_time`,
    `hasDerivAt_symmetricFresnelSchwartzPairing_zero`.
  - Section 5, Eq. (45) and unnumbered PDE:
    `tendsto_abelAsymmetricFresnelKernel`, `hasDerivAt_snd_fresnelSchwartzPairing`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter FourierTransform MeasureTheory Set
open scoped ContDiff Real SchwartzMap Topology

namespace Papers.arxiv_2212_06913

/-! ### Fourier Characteristic Functions of Symmetric and Asymmetric Fresnel Kernels -/

/-- Symmetric Fresnel Fourier characteristic multiplier
$$\widehat{u}_{2\alpha}(\gamma, t) = \cos(|\gamma|^\alpha t).$$ -/
noncomputable def symmetricFresnelCharFun (α γ t : ℝ) : ℂ :=
  (Real.cos (|γ| ^ α * t) : ℂ)

/-- Definitional unfolding of `symmetricFresnelCharFun`. -/
theorem symmetricFresnelCharFun_def (α γ t : ℝ) :
    symmetricFresnelCharFun α γ t = (Real.cos (|γ| ^ α * t) : ℂ) :=
  rfl

/-- Initial time value $\widehat{u}_{2\alpha}(\gamma, 0) = 1$. -/
@[simp]
theorem symmetricFresnelCharFun_zero_time (α γ : ℝ) :
    symmetricFresnelCharFun α γ 0 = 1 := by
  simp [symmetricFresnelCharFun_def]

/-- Zero-frequency value $\widehat{u}_{2\alpha}(0, t) = 1$ for $\alpha > 0$. -/
theorem symmetricFresnelCharFun_zero_freq {α : ℝ} (hα : 0 < α) (t : ℝ) :
    symmetricFresnelCharFun α 0 t = 1 := by
  simp [symmetricFresnelCharFun_def, Real.zero_rpow hα.ne']

/-- Frequency parity $\widehat{u}_{2\alpha}(-\gamma, t) = \widehat{u}_{2\alpha}(\gamma, t)$. -/
theorem symmetricFresnelCharFun_neg_freq (α γ t : ℝ) :
    symmetricFresnelCharFun α (-γ) t = symmetricFresnelCharFun α γ t := by
  simp [symmetricFresnelCharFun_def, abs_neg]

private lemma fresnel_phase_eq_ofReal_mul_I (α γ t : ℝ) :
    Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ) =
      ((Real.sign γ * (|γ| ^ α * t) : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

private lemma neg_fresnel_phase_eq_ofReal_mul_I (α γ t : ℝ) :
    -(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)) =
      ((-(Real.sign γ * (|γ| ^ α * t)) : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

/-- Complex exponential decomposition of the symmetric Fresnel Fourier multiplier for `0 < α`:
$$\widehat{u}_{2\alpha}(\gamma, t) = \frac{1}{2}
  \left(e^{i\,\mathrm{sgn}(\gamma)|\gamma|^\alpha t} +
    e^{-i\,\mathrm{sgn}(\gamma)|\gamma|^\alpha t}\right).$$ -/
theorem symmetricFresnelCharFun_eq_half_cexp {α : ℝ} (hα : 0 < α) (γ t : ℝ) :
    symmetricFresnelCharFun α γ t =
      (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)) +
          Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)))) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [symmetricFresnelCharFun_zero_freq hα t]
    norm_num
  · have hcos :
        (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)) +
            Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)))) =
          (Real.cos (Real.sign γ * (|γ| ^ α * t)) : ℂ) := by
      rw [neg_fresnel_phase_eq_ofReal_mul_I, fresnel_phase_eq_ofReal_mul_I,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hcos, symmetricFresnelCharFun_def]
    congr 1
    rcases lt_trichotomy γ 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt]
      simp [Real.cos_neg]
    · exact (hγ rfl).elim
    · rw [Real.sign_of_pos hgt]
      simp

/-- Asymmetric Fresnel Fourier characteristic multiplier matching $u_{2\alpha, p}(x, t)$ under
$\widehat{u}(\gamma, t) = \int_{-\infty}^{+\infty} e^{i\gamma x} u(x, t)\,\mathrm{d}x$:
$$\widehat{u}_{2\alpha, p}(\gamma, t) =
  p\,e^{i\,\mathrm{sgn}(\gamma)|\gamma|^\alpha t} +
  (1 - p)\,e^{-i\,\mathrm{sgn}(\gamma)|\gamma|^\alpha t}.$$ -/
noncomputable def asymmetricFresnelCharFun (α p γ t : ℝ) : ℂ :=
  (p : ℂ) * Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)) +
    ((1 - p : ℝ) : ℂ) * Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)))

/-- Definitional unfolding of `asymmetricFresnelCharFun`. -/
theorem asymmetricFresnelCharFun_def (α p γ t : ℝ) :
    asymmetricFresnelCharFun α p γ t =
      (p : ℂ) * Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)) +
        ((1 - p : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ))) :=
  rfl

/-- At $p = 1/2$, `asymmetricFresnelCharFun` reduces to `symmetricFresnelCharFun`. -/
theorem asymmetricFresnelCharFun_half {α : ℝ} (hα : 0 < α) (γ t : ℝ) :
    asymmetricFresnelCharFun α (1 / 2) γ t = symmetricFresnelCharFun α γ t := by
  rw [asymmetricFresnelCharFun_def, symmetricFresnelCharFun_eq_half_cexp hα γ t]
  push_cast
  ring

/-- Initial time value $\widehat{u}_{2\alpha, p}(\gamma, 0) = 1$. -/
@[simp]
theorem asymmetricFresnelCharFun_zero_time (α p γ : ℝ) :
    asymmetricFresnelCharFun α p γ 0 = 1 := by
  simp [asymmetricFresnelCharFun_def]

/-- Zero-frequency value $\widehat{u}_{2\alpha, p}(0, t) = 1$ for $\alpha > 0$. -/
theorem asymmetricFresnelCharFun_zero_freq {α : ℝ} (hα : 0 < α) (p t : ℝ) :
    asymmetricFresnelCharFun α p 0 t = 1 := by
  simp [asymmetricFresnelCharFun_def, Real.zero_rpow hα.ne']

private lemma norm_asymmetricFresnelCharFun_le_abs (p α γ t : ℝ) :
    ‖asymmetricFresnelCharFun α p γ t‖ ≤ |p| + |1 - p| := by
  rw [asymmetricFresnelCharFun_def]
  calc ‖(p : ℂ) * Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)) +
        ((1 - p : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)))‖
      ≤ ‖(p : ℂ) * Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ))‖ +
          ‖((1 - p : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)))‖ :=
        norm_add_le _ _
    _ = |p| + |1 - p| := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          neg_fresnel_phase_eq_ofReal_mul_I, fresnel_phase_eq_ofReal_mul_I,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        simp

/-- Uniform bound $\|\widehat{u}_{2\alpha, p}(\gamma, t)\| \le 1$ for $p \in [0, 1]$. -/
theorem norm_asymmetricFresnelCharFun_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (α γ t : ℝ) :
    ‖asymmetricFresnelCharFun α p γ t‖ ≤ 1 := by
  calc ‖asymmetricFresnelCharFun α p γ t‖ ≤ |p| + |1 - p| :=
        norm_asymmetricFresnelCharFun_le_abs p α γ t
    _ = 1 := by
        rw [abs_of_nonneg hp0, abs_of_nonneg (sub_nonneg.mpr hp1)]
        ring

/-- First time derivative of the asymmetric Fresnel Fourier multiplier:
$$\frac{\partial}{\partial t} \widehat{u}_{2\alpha, p}(\gamma, t) =
  p\,i\,\mathrm{sgn}(\gamma)|\gamma|^\alpha e^{i\,\mathrm{sgn}(\gamma)|\gamma|^\alpha t} -
  (1 - p)\,i\,\mathrm{sgn}(\gamma)|\gamma|^\alpha
    e^{-i\,\mathrm{sgn}(\gamma)|\gamma|^\alpha t}.$$ -/
theorem hasDerivAt_asymmetricFresnelCharFun (α p γ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ asymmetricFresnelCharFun α p γ s)
      ((p : ℂ) * (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)) -
        ((1 - p : ℝ) : ℂ) * (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)))) t := by
  let z₀ : ℂ := Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)
  have harg : ∀ s : ℝ, Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ) = z₀ * (s : ℂ) :=
    fun s ↦ by dsimp [z₀]; push_cast; ring
  have hd_pos : HasDerivAt (fun s : ℝ ↦ z₀ * (s : ℂ)) z₀ t := by
    simpa [mul_one] using (hasDerivAt_id t).ofReal_comp.const_mul z₀
  have hd_neg : HasDerivAt (fun s : ℝ ↦ -(z₀ * (s : ℂ))) (-z₀) t := hd_pos.neg
  have he_pos : HasDerivAt (fun s : ℝ ↦ Complex.exp (z₀ * (s : ℂ)))
      (Complex.exp (z₀ * (t : ℂ)) * z₀) t := hd_pos.cexp
  have he_neg : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(z₀ * (s : ℂ))))
      (Complex.exp (-(z₀ * (t : ℂ))) * (-z₀)) t := hd_neg.cexp
  have hfun : (fun s : ℝ ↦ asymmetricFresnelCharFun α p γ s) =
      fun s : ℝ ↦ (p : ℂ) * Complex.exp (z₀ * (s : ℂ)) +
        ((1 - p : ℝ) : ℂ) * Complex.exp (-(z₀ * (s : ℂ))) := by
    ext s; simp only [asymmetricFresnelCharFun_def, harg]
  rw [hfun]
  convert (he_pos.const_mul (p : ℂ)).add (he_neg.const_mul ((1 - p : ℝ) : ℂ)) using 1
  dsimp [z₀]
  rw [harg t]
  dsimp [z₀]
  ring

/-- Second-order Fourier-space Cauchy ODE satisfied by $\widehat{u}_{2\alpha, p}(\gamma, t)$
for all $\alpha > 0$ (Marchione and Orsingher, Section 2 line 189, Section 3 line 278, and
Section 5 line 388):
$$\frac{\partial^2}{\partial t^2} \widehat{u}_{2\alpha, p}(\gamma, t) =
  -|\gamma|^{2\alpha} \widehat{u}_{2\alpha, p}(\gamma, t).$$ -/
theorem hasDerivAt_snd_asymmetricFresnelCharFun {α : ℝ} (hα : 0 < α) (p γ t : ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ asymmetricFresnelCharFun α p γ s)
      (-((|γ| ^ (2 * α) : ℝ) : ℂ) * asymmetricFresnelCharFun α p γ t) t := by
  let z₀ : ℂ := Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)
  have harg : ∀ s : ℝ, Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ) = z₀ * (s : ℂ) :=
    fun s ↦ by dsimp [z₀]; push_cast; ring
  have hderiv_eq : (deriv fun s : ℝ ↦ asymmetricFresnelCharFun α p γ s) =
      fun s : ℝ ↦ (p : ℂ) * z₀ * Complex.exp (z₀ * (s : ℂ)) -
        ((1 - p : ℝ) : ℂ) * z₀ * Complex.exp (-(z₀ * (s : ℂ))) := by
    ext s
    rw [(hasDerivAt_asymmetricFresnelCharFun α p γ s).deriv]
    dsimp [z₀]; rw [harg s]
  rw [hderiv_eq]
  have hd_pos : HasDerivAt (fun s : ℝ ↦ z₀ * (s : ℂ)) z₀ t := by
    simpa [mul_one] using (hasDerivAt_id t).ofReal_comp.const_mul z₀
  have hd_neg : HasDerivAt (fun s : ℝ ↦ -(z₀ * (s : ℂ))) (-z₀) t := hd_pos.neg
  have he_pos : HasDerivAt (fun s : ℝ ↦ Complex.exp (z₀ * (s : ℂ)))
      (Complex.exp (z₀ * (t : ℂ)) * z₀) t := hd_pos.cexp
  have he_neg : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(z₀ * (s : ℂ))))
      (Complex.exp (-(z₀ * (t : ℂ))) * (-z₀)) t := hd_neg.cexp
  have hz_sq : z₀ ^ 2 = -((|γ| ^ (2 * α) : ℝ) : ℂ) := by
    rcases eq_or_ne γ 0 with rfl | hγ
    · have h0a : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
      have h02a : (0 : ℝ) ^ (2 * α) = 0 := Real.zero_rpow (by positivity)
      simp [z₀, h0a, h02a]
    · have hsgn : (Real.sign γ) ^ 2 = 1 := by
        rcases lt_trichotomy γ 0 with hlt | rfl | hgt
        · simp [Real.sign_of_neg hlt]
        · exact (hγ rfl).elim
        · simp [Real.sign_of_pos hgt]
      have hrpow : (|γ| ^ α) ^ 2 = |γ| ^ (2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg γ), mul_comm α _]
        norm_num
      dsimp [z₀]
      calc (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) ^ 2
          = Complex.I ^ 2 * ((Real.sign γ ^ 2 : ℝ) : ℂ) * (((|γ| ^ α) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
        _ = -((|γ| ^ (2 * α) : ℝ) : ℂ) := by
            rw [Complex.I_sq, hsgn, hrpow]; push_cast; ring
  convert (he_pos.const_mul ((p : ℂ) * z₀)).sub
    (he_neg.const_mul (((1 - p : ℝ) : ℂ) * z₀)) using 1
  rw [asymmetricFresnelCharFun_def, harg t]
  have hcalc : (p : ℂ) * z₀ * (Complex.exp (z₀ * (t : ℂ)) * z₀) -
      ((1 - p : ℝ) : ℂ) * z₀ * (Complex.exp (-(z₀ * (t : ℂ))) * -z₀) =
      z₀ ^ 2 * ((p : ℂ) * Complex.exp (z₀ * (t : ℂ)) +
        ((1 - p : ℝ) : ℂ) * Complex.exp (-(z₀ * (t : ℂ)))) := by ring
  rw [hcalc, hz_sq]

/-- Initial zero-velocity condition $\partial_t \widehat{u}_{2\alpha}(\gamma, 0) = 0$ for the
symmetric Fresnel Fourier multiplier (Marchione and Orsingher, Section 2 line 189 and Section 3
line 278). -/
theorem hasDerivAt_symmetricFresnelCharFun_zero (α γ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ symmetricFresnelCharFun α γ s) 0 0 := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ |γ| ^ α * s) (|γ| ^ α) 0 := by
    simpa [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (|γ| ^ α)
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.cos (|γ| ^ α * s))
      (-Real.sin (|γ| ^ α * 0) * |γ| ^ α) 0 :=
    (Real.hasDerivAt_cos (|γ| ^ α * 0)).comp (0 : ℝ) hd1
  rw [mul_zero, Real.sin_zero, neg_zero, zero_mul] at hd2
  have hfun : (fun s : ℝ ↦ symmetricFresnelCharFun α γ s) =
      fun s : ℝ ↦ ((Real.cos (|γ| ^ α * s) : ℝ) : ℂ) := rfl
  rw [hfun]
  convert hd2.ofReal_comp using 1

/-! ### Abel-Damped Fourier Inversion & Oscillatory Integral Representation -/

/-- Abel-damped symmetric Fresnel Fourier inversion integral for damping $\varepsilon > 0$,
order $\alpha > 1$, position $x \in \mathbb{R}$, and time $t > 0$:
$$u_{2\alpha}^{(\varepsilon)}(x, t) = \frac{1}{2\pi} \int_{-\infty}^{+\infty}
  e^{-\varepsilon |\gamma|^\alpha t} \cos(|\gamma|^\alpha t) \cos(\gamma x)\,\mathrm{d}\gamma.$$ -/
noncomputable def abelSymmetricFresnelKernel (ε α x t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) * Real.cos (|γ| ^ α * t) * Real.cos (γ * x)

/-- Definitional unfolding of `abelSymmetricFresnelKernel`. -/
theorem abelSymmetricFresnelKernel_def (ε α x t : ℝ) :
    abelSymmetricFresnelKernel ε α x t =
      (2 * Real.pi)⁻¹ *
        ∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) * Real.cos (|γ| ^ α * t) * Real.cos (γ * x) :=
  rfl

/-- Spatial symmetry $u_{2\alpha}^{(\varepsilon)}(-x, t) = u_{2\alpha}^{(\varepsilon)}(x, t)$. -/
theorem abelSymmetricFresnelKernel_neg (ε α x t : ℝ) :
    abelSymmetricFresnelKernel ε α (-x) t = abelSymmetricFresnelKernel ε α x t := by
  simp only [abelSymmetricFresnelKernel_def, mul_neg, Real.cos_neg]

private lemma integrable_exp_neg_mul_rpow_abs {c α : ℝ} (hc : 0 < c) (hα : 1 ≤ α) :
    Integrable (fun γ : ℝ ↦ Real.exp (-c * |γ| ^ α)) volume := by
  have hcont : Continuous fun γ : ℝ ↦ Real.exp (-c * |γ| ^ α) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)))
  have h_icc : IntegrableOn (fun γ : ℝ ↦ Real.exp (-c * |γ| ^ α)) (Icc (-1 : ℝ) 1) volume :=
    hcont.integrableOn_Icc
  have h_ioi : IntegrableOn (fun γ : ℝ ↦ Real.exp (-c * |γ| ^ α)) (Ioi (1 : ℝ)) volume := by
    have hbase : IntegrableOn (fun γ : ℝ ↦ Real.exp (-c * γ)) (Ioi (0 : ℝ)) volume := by
      have h0 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) hc
      refine h0.congr_fun (fun γ (hγ : 0 < γ) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [sub_self, Real.rpow_zero, one_mul, neg_mul]
    refine (hbase.mono_set (Ioi_subset_Ioi zero_le_one)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 1 < γ)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    have hpow : γ ≤ |γ| ^ α := by
      rw [abs_of_pos (by linarith : 0 < γ)]
      calc γ = γ ^ (1 : ℝ) := (Real.rpow_one γ).symm
        _ ≤ γ ^ α := Real.rpow_le_rpow_of_exponent_le hγ.le hα
    nlinarith
  have h_iio : IntegrableOn (fun γ : ℝ ↦ Real.exp (-c * |γ| ^ α)) (Iio (-1 : ℝ)) volume := by
    have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun γ : ℝ ↦ Real.exp (-c * |γ| ^ α)) (s := Ioi (1 : ℝ))
    have hpre : Neg.neg ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
      ext γ; simp [lt_neg]
    rw [hpre] at hcomp
    have heq : (fun γ : ℝ ↦ Real.exp (-c * |-γ| ^ α)) = fun γ : ℝ ↦ Real.exp (-c * |γ| ^ α) := by
      ext γ; simp [abs_neg]
    exact (heq ▸ hcomp.mpr h_ioi)
  have hunion : Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ioi (1 : ℝ) = univ := by
    ext γ
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    by_cases h1 : γ < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : γ ≤ 1
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_le.mp h2)
  rw [← integrableOn_univ, ← hunion]
  exact (h_iio.union h_icc).union h_ioi

private lemma integrable_abelSymmetricFresnelIntegrand
    {ε α : ℝ} (hε : 0 < ε) (hα : 1 ≤ α) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable
      (fun γ : ℝ ↦ Real.exp (-ε * |γ| ^ α * t) * Real.cos (|γ| ^ α * t) * Real.cos (γ * x))
      volume := by
  have hcont : Continuous
      (fun γ : ℝ ↦ Real.exp (-ε * |γ| ^ α * t) * Real.cos (|γ| ^ α * t) * Real.cos (γ * x)) :=
    ((Real.continuous_exp.comp
        ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).mul
          continuous_const)).mul
      (Real.continuous_cos.comp
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_const))).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  refine (integrable_exp_neg_mul_rpow_abs (mul_pos hε ht) hα).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun γ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hc1 : |Real.cos (|γ| ^ α * t)| ≤ 1 := Real.abs_cos_le_one _
  have hc2 : |Real.cos (γ * x)| ≤ 1 := Real.abs_cos_le_one _
  have hre : -ε * |γ| ^ α * t = -(ε * t) * |γ| ^ α := by ring
  rw [hre]
  calc Real.exp (-(ε * t) * |γ| ^ α) * |Real.cos (|γ| ^ α * t)| * |Real.cos (γ * x)|
      ≤ Real.exp (-(ε * t) * |γ| ^ α) * 1 * 1 := by
        gcongr
    _ = Real.exp (-(ε * t) * |γ| ^ α) := by ring

/-- Exact change-of-variables identity connecting the Abel-damped symmetric Fresnel integral
to the damped generalized Airy integrals for `0 < ε`, `1 < α`, and `0 < t`:
$$u_{2\alpha}^{(\varepsilon)}(x, t) = \frac{1}{2(\alpha t)^{1/\alpha}} \left[
  \frac{1}{\pi} \int_0^{+\infty} e^{-\varepsilon s^\alpha / \alpha}
    \cos\!\left(s \frac{x}{(\alpha t)^{1/\alpha}} + \frac{s^\alpha}{\alpha}\right)\,\mathrm{d}s +
  \frac{1}{\pi} \int_0^{+\infty} e^{-\varepsilon s^\alpha / \alpha}
    \cos\!\left(s \frac{-x}{(\alpha t)^{1/\alpha}} + \frac{s^\alpha}{\alpha}\right)\,\mathrm{d}s
\right].$$ -/
theorem abelSymmetricFresnelKernel_eq_airy_damped
    {ε α x t : ℝ} (hε : 0 < ε) (hα : 1 < α) (ht : 0 < t) :
    abelSymmetricFresnelKernel ε α x t =
      (2 * (α * t) ^ (1 / α))⁻¹ *
        (((Real.pi)⁻¹ *
            ∫ s in Ioi (0 : ℝ),
              Real.exp (-ε * s ^ α / α) * Real.cos (s * (x / (α * t) ^ (1 / α)) + s ^ α / α)) +
          ((Real.pi)⁻¹ *
            ∫ s in Ioi (0 : ℝ),
              Real.exp (-ε * s ^ α / α) *
                Real.cos (s * (-x / (α * t) ^ (1 / α)) + s ^ α / α))) := by
  have hα_pos : 0 < α := by linarith
  let f : ℝ → ℝ := fun γ ↦
    Real.exp (-ε * |γ| ^ α * t) * Real.cos (|γ| ^ α * t) * Real.cos (γ * x)
  have hf_int : Integrable f volume := integrable_abelSymmetricFresnelIntegrand hε hα.le x ht
  have hf_even : ∀ γ : ℝ, f (-γ) = f γ := fun γ ↦ by
    dsimp [f]; rw [abs_neg, show -γ * x = -(γ * x) by ring, Real.cos_neg]
  have hsplit : (∫ γ : ℝ, f γ) = 2 * ∫ γ in Ioi (0 : ℝ), f γ := by
    have h1 : (∫ γ : ℝ, f γ) = (∫ γ in Iic (0 : ℝ), f γ) + ∫ γ in Ioi (0 : ℝ), f γ := by
      rw [← compl_Iic]
      exact (integral_add_compl measurableSet_Iic hf_int).symm
    have h2 : (∫ γ in Iic (0 : ℝ), f γ) = ∫ γ in Ioi (0 : ℝ), f γ := by
      have hcomp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioi (0 : ℝ))
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
        ext γ; simp
      rw [hpre] at hcomp
      rw [integral_Iic_eq_integral_Iio, ← hcomp]
      refine setIntegral_congr_fun measurableSet_Iio fun γ _ ↦ (hf_even γ).symm
    rw [h1, h2]; ring
  have htrig : (∫ γ in Ioi (0 : ℝ), f γ) =
      (1 / 2 : ℝ) *
        ((∫ γ in Ioi (0 : ℝ),
            Real.exp (-ε * γ ^ α * t) * Real.cos (γ * x + γ ^ α * t)) +
          (∫ γ in Ioi (0 : ℝ),
            Real.exp (-ε * γ ^ α * t) * Real.cos (γ * (-x) + γ ^ α * t))) := by
    have h_int1 : IntegrableOn
        (fun γ : ℝ ↦ Real.exp (-ε * γ ^ α * t) * Real.cos (γ * x + γ ^ α * t))
        (Ioi (0 : ℝ)) volume := by
      refine (integrable_exp_neg_mul_rpow_abs (mul_pos hε ht) hα.le).integrableOn.mono'
        (((Real.continuous_exp.comp
            ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le)).mul
              continuous_const)).mul
          (Real.continuous_cos.comp
            ((continuous_id.mul continuous_const).add
              ((continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le).mul
                continuous_const)))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hγ]
      have hre : -ε * γ ^ α * t = -(ε * t) * γ ^ α := by ring
      rw [hre]
      calc Real.exp (-(ε * t) * γ ^ α) * |Real.cos (γ * x + γ ^ α * t)|
          ≤ Real.exp (-(ε * t) * γ ^ α) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
        _ = Real.exp (-(ε * t) * γ ^ α) := mul_one _
    have h_int2 : IntegrableOn
        (fun γ : ℝ ↦ Real.exp (-ε * γ ^ α * t) * Real.cos (γ * (-x) + γ ^ α * t))
        (Ioi (0 : ℝ)) volume := by
      refine (integrable_exp_neg_mul_rpow_abs (mul_pos hε ht) hα.le).integrableOn.mono'
        (((Real.continuous_exp.comp
            ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le)).mul
              continuous_const)).mul
          (Real.continuous_cos.comp
            ((continuous_id.mul continuous_const).add
              ((continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le).mul
                continuous_const)))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hγ]
      have hre : -ε * γ ^ α * t = -(ε * t) * γ ^ α := by ring
      rw [hre]
      calc Real.exp (-(ε * t) * γ ^ α) * |Real.cos (γ * (-x) + γ ^ α * t)|
          ≤ Real.exp (-(ε * t) * γ ^ α) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
        _ = Real.exp (-(ε * t) * γ ^ α) := mul_one _
    rw [← integral_add h_int1 h_int2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    dsimp [f]
    rw [abs_of_pos hγ, Real.cos_add, Real.cos_add, show γ * (-x) = -(γ * x) by ring,
      Real.cos_neg, Real.sin_neg]
    ring
  let c : ℝ := (α * t) ^ (1 / α)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos hα_pos ht) _
  have hc_pow : c ^ α = α * t := by
    dsimp [c]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hscale_y : ∀ y : ℝ,
      (∫ γ in Ioi (0 : ℝ), Real.exp (-ε * γ ^ α * t) * Real.cos (γ * y + γ ^ α * t)) =
        c⁻¹ * ∫ s in Ioi (0 : ℝ), Real.exp (-ε * s ^ α / α) * Real.cos (s * (y / c) + s ^ α / α) :=
    fun y ↦ by
      have hsub := integral_comp_mul_left_Ioi
        (fun s : ℝ ↦ Real.exp (-ε * s ^ α / α) * Real.cos (s * (y / c) + s ^ α / α)) 0 hc_pos
      rw [mul_zero, smul_eq_mul] at hsub
      have hcongr :
          (∫ γ in Ioi (0 : ℝ), Real.exp (-ε * γ ^ α * t) * Real.cos (γ * y + γ ^ α * t)) =
            ∫ γ in Ioi (0 : ℝ),
              Real.exp (-ε * (c * γ) ^ α / α) * Real.cos (c * γ * (y / c) + (c * γ) ^ α / α) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
        have hpow : (c * γ) ^ α = (α * t) * γ ^ α := by
          rw [Real.mul_rpow hc_pos.le hγ.le, hc_pow]
        have he1 : -ε * (c * γ) ^ α / α = -ε * γ ^ α * t := by
          rw [hpow]; field_simp [hα_pos.ne']
        have he2 : (c * γ) * (y / c) + (c * γ) ^ α / α = γ * y + γ ^ α * t := by
          rw [hpow]; field_simp [hc_pos.ne', hα_pos.ne']
        rw [he1, he2]
      rw [hcongr]
      exact hsub
  rw [abelSymmetricFresnelKernel_def, hsplit, htrig, hscale_y x, hscale_y (-x)]
  dsimp [c]
  rw [mul_inv, mul_inv]
  ring

/-- Convergence of the Abel-damped symmetric Fresnel Fourier integral to the generalized Airy
kernel as $\varepsilon \to 0^+$ for `1 < α`, `x : ℝ`, and `0 < t`:
$$\lim_{\varepsilon \to 0^+} u_{2\alpha}^{(\varepsilon)}(x, t) = u_{2\alpha}(x, t).$$ -/
theorem tendsto_abelSymmetricFresnelKernel
    {α : ℝ} (hα : 1 < α) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ abelSymmetricFresnelKernel ε α x t) (𝓝[>] 0)
      (𝓝 (symmetricFractionalAiryKernel α x t)) := by
  have h1 := (tendsto_integral_exp_neg_cos_fractionalAiry hα (x / (α * t) ^ (1 / α))).const_mul
    (Real.pi)⁻¹
  have h2 := (tendsto_integral_exp_neg_cos_fractionalAiry hα (-x / (α * t) ^ (1 / α))).const_mul
    (Real.pi)⁻¹
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [inv_mul_cancel_left₀ hpi] at h1 h2
  have hsum := (h1.add h2).const_mul (2 * (α * t) ^ (1 / α))⁻¹
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (abelSymmetricFresnelKernel_eq_airy_damped (x := x) hε hα ht).symm

/-- Integer-order specialization ($n \ge 2$) of `tendsto_abelSymmetricFresnelKernel`. -/
theorem tendsto_abelSymmetricFresnelKernel_natCast
    {n : ℕ} (hn : 2 ≤ n) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ abelSymmetricFresnelKernel ε (n : ℝ) x t) (𝓝[>] 0)
      (𝓝 (symmetricFractionalAiryKernel (n : ℝ) x t)) :=
  tendsto_abelSymmetricFresnelKernel (by exact_mod_cast hn) x ht

/-- Abel-damped asymmetric Fresnel Fourier inversion integral for damping $\varepsilon > 0$,
order $\alpha > 1$, skewness weight $p \in \mathbb{R}$, position $x \in \mathbb{R}$, and time
$t > 0$:
$$u_{2\alpha, p}^{(\varepsilon)}(x, t) = \frac{1}{2\pi} \int_{-\infty}^{+\infty}
  e^{-\varepsilon |\gamma|^\alpha t}
  \left[p \cos(\gamma x - \mathrm{sgn}(\gamma)|\gamma|^\alpha t) +
    (1 - p) \cos(\gamma x + \mathrm{sgn}(\gamma)|\gamma|^\alpha t)\right]\mathrm{d}\gamma.$$ -/
noncomputable def abelAsymmetricFresnelKernel (ε α p x t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) *
      (p * Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)) +
        (1 - p) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t)))

/-- Definitional unfolding of `abelAsymmetricFresnelKernel`. -/
theorem abelAsymmetricFresnelKernel_def (ε α p x t : ℝ) :
    abelAsymmetricFresnelKernel ε α p x t =
      (2 * Real.pi)⁻¹ *
        ∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) *
          (p * Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)) +
            (1 - p) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t))) :=
  rfl

/-- At $p = 1/2$, `abelAsymmetricFresnelKernel` coincides with `abelSymmetricFresnelKernel`. -/
theorem abelAsymmetricFresnelKernel_half {α : ℝ} (hα : 0 < α) (ε x t : ℝ) :
    abelAsymmetricFresnelKernel ε α (1 / 2) x t = abelSymmetricFresnelKernel ε α x t := by
  rw [abelAsymmetricFresnelKernel_def, abelSymmetricFresnelKernel_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rcases lt_trichotomy γ 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, neg_one_mul, Real.cos_sub, Real.cos_add, Real.cos_neg]
    ring
  · simp [Real.zero_rpow hα.ne']
  · rw [Real.sign_of_pos hgt, Real.cos_sub, Real.cos_add]
    ring

private lemma measurable_real_sign : Measurable Real.sign := by
  have hdef : Real.sign = fun x : ℝ ↦ if x < 0 then (-1 : ℝ) else if 0 < x then 1 else 0 := by
    ext x
    split_ifs with h1 h2
    · exact Real.sign_of_neg h1
    · exact Real.sign_of_pos h2
    · have hx0 : x = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      simp [hx0]
  rw [hdef]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma abs_real_sign_le_one (γ : ℝ) : |Real.sign γ| ≤ 1 := by
  rcases lt_trichotomy γ 0 with hlt | rfl | hgt
  · simp [Real.sign_of_neg hlt]
  · simp
  · simp [Real.sign_of_pos hgt]

private lemma integrable_abelAsymmetricBasisIntegrand
    {ε α : ℝ} (hε : 0 < ε) (hα : 1 ≤ α) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable
      (fun γ : ℝ ↦ Real.exp (-ε * |γ| ^ α * t) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t)))
      volume := by
  have hmeas : AEStronglyMeasurable
      (fun γ : ℝ ↦ Real.exp (-ε * |γ| ^ α * t) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t)))
      volume :=
    ((Real.continuous_exp.comp
        ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).mul
          continuous_const)).measurable.mul
      (Real.continuous_cos.measurable.comp
        ((continuous_id.mul continuous_const).measurable.add
          (measurable_real_sign.mul
            ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
              continuous_const).measurable)))).aestronglyMeasurable
  refine (integrable_exp_neg_mul_rpow_abs (mul_pos hε ht) hα).mono' hmeas
    (Eventually.of_forall fun γ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hre : -ε * |γ| ^ α * t = -(ε * t) * |γ| ^ α := by ring
  rw [hre]
  calc Real.exp (-(ε * t) * |γ| ^ α) * |Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t))|
      ≤ Real.exp (-(ε * t) * |γ| ^ α) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
    _ = Real.exp (-(ε * t) * |γ| ^ α) := mul_one _

/-- Exact change-of-variables identity connecting the Abel-damped asymmetric Fresnel integral
to the damped generalized Airy integrals for `0 < ε`, `1 < α`, and `0 < t`:
$$u_{2\alpha, p}^{(\varepsilon)}(x, t) = \frac{1}{(\alpha t)^{1/\alpha}} \left[
  \frac{p}{\pi} \int_0^{+\infty} e^{-\varepsilon s^\alpha / \alpha}
    \cos\!\left(s \frac{-x}{(\alpha t)^{1/\alpha}} + \frac{s^\alpha}{\alpha}\right)\,\mathrm{d}s +
  \frac{1 - p}{\pi} \int_0^{+\infty} e^{-\varepsilon s^\alpha / \alpha}
    \cos\!\left(s \frac{x}{(\alpha t)^{1/\alpha}} + \frac{s^\alpha}{\alpha}\right)\,\mathrm{d}s
\right].$$ -/
theorem abelAsymmetricFresnelKernel_eq_airy_damped
    {ε α p x t : ℝ} (hε : 0 < ε) (hα : 1 < α) (ht : 0 < t) :
    abelAsymmetricFresnelKernel ε α p x t =
      ((α * t) ^ (1 / α))⁻¹ *
        (p * ((Real.pi)⁻¹ *
            ∫ s in Ioi (0 : ℝ),
              Real.exp (-ε * s ^ α / α) * Real.cos (s * (-x / (α * t) ^ (1 / α)) + s ^ α / α)) +
          (1 - p) * ((Real.pi)⁻¹ *
            ∫ s in Ioi (0 : ℝ),
              Real.exp (-ε * s ^ α / α) * Real.cos (s * (x / (α * t) ^ (1 / α)) + s ^ α / α))) := by
  have hα_pos : 0 < α := by linarith
  have h0_eval : ∀ y : ℝ,
      abelAsymmetricFresnelKernel ε α 0 y t =
        ((α * t) ^ (1 / α))⁻¹ * ((Real.pi)⁻¹ *
          ∫ s in Ioi (0 : ℝ),
            Real.exp (-ε * s ^ α / α) * Real.cos (s * (y / (α * t) ^ (1 / α)) + s ^ α / α)) := by
    intro y
    let f : ℝ → ℝ := fun γ ↦
      Real.exp (-ε * |γ| ^ α * t) * Real.cos (γ * y + Real.sign γ * (|γ| ^ α * t))
    have hf_int : Integrable f volume :=
      integrable_abelAsymmetricBasisIntegrand hε hα.le y ht
    have hf_even : ∀ γ : ℝ, f (-γ) = f γ := fun γ ↦ by
      dsimp [f]
      rw [abs_neg, Real.sign_neg,
        show -γ * y + -Real.sign γ * (|γ| ^ α * t) = -(γ * y + Real.sign γ * (|γ| ^ α * t)) by ring,
        Real.cos_neg]
    have hsplit : (∫ γ : ℝ, f γ) = 2 * ∫ γ in Ioi (0 : ℝ), f γ := by
      have h1 : (∫ γ : ℝ, f γ) = (∫ γ in Iic (0 : ℝ), f γ) + ∫ γ in Ioi (0 : ℝ), f γ := by
        rw [← compl_Iic]
        exact (integral_add_compl measurableSet_Iic hf_int).symm
      have h2 : (∫ γ in Iic (0 : ℝ), f γ) = ∫ γ in Ioi (0 : ℝ), f γ := by
        have hcomp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioi (0 : ℝ))
        have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
          ext γ; simp
        rw [hpre] at hcomp
        rw [integral_Iic_eq_integral_Iio, ← hcomp]
        refine setIntegral_congr_fun measurableSet_Iio fun γ _ ↦ (hf_even γ).symm
      rw [h1, h2]; ring
    let c : ℝ := (α * t) ^ (1 / α)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos hα_pos ht) _
    have hc_pow : c ^ α = α * t := by
      dsimp [c]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hscale :
        (∫ γ in Ioi (0 : ℝ), f γ) =
          c⁻¹ * ∫ s in Ioi (0 : ℝ),
            Real.exp (-ε * s ^ α / α) * Real.cos (s * (y / c) + s ^ α / α) := by
      have hsub := integral_comp_mul_left_Ioi
        (fun s : ℝ ↦ Real.exp (-ε * s ^ α / α) * Real.cos (s * (y / c) + s ^ α / α)) 0 hc_pos
      rw [mul_zero, smul_eq_mul] at hsub
      have hcongr :
          (∫ γ in Ioi (0 : ℝ), f γ) =
            ∫ γ in Ioi (0 : ℝ),
              Real.exp (-ε * (c * γ) ^ α / α) * Real.cos (c * γ * (y / c) + (c * γ) ^ α / α) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
        dsimp [f]
        have hpow : (c * γ) ^ α = (α * t) * γ ^ α := by
          rw [Real.mul_rpow hc_pos.le hγ.le, hc_pow]
        rw [abs_of_pos hγ, Real.sign_of_pos hγ]
        have he1' : -ε * (c * γ) ^ α / α = -ε * γ ^ α * t := by
          rw [hpow]; field_simp [hα_pos.ne']
        have he2 : (c * γ) * (y / c) + (c * γ) ^ α / α =
            γ * y + 1 * (γ ^ α * t) := by
          rw [hpow]; field_simp [hc_pos.ne', hα_pos.ne']
        rw [he1', he2]
      rw [hcongr]
      exact hsub
    rw [abelAsymmetricFresnelKernel_def]
    have hcongr0 :
        (∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) *
          ((0 : ℝ) * Real.cos (γ * y - Real.sign γ * (|γ| ^ α * t)) +
            (1 - 0) * Real.cos (γ * y + Real.sign γ * (|γ| ^ α * t)))) =
        ∫ γ : ℝ, f γ := by
      refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      dsimp [f]; ring
    rw [hcongr0, hsplit, hscale]
    dsimp [c]
    rw [mul_inv]
    ring
  have h1_eval :
      abelAsymmetricFresnelKernel ε α 1 x t = abelAsymmetricFresnelKernel ε α 0 (-x) t := by
    rw [abelAsymmetricFresnelKernel_def, abelAsymmetricFresnelKernel_def]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
    dsimp only
    have hcos : Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)) =
        Real.cos (γ * (-x) + Real.sign γ * (|γ| ^ α * t)) := by
      rw [← Real.cos_neg]
      congr 1
      ring
    rw [hcos]
    ring
  have hlin : abelAsymmetricFresnelKernel ε α p x t =
      p * abelAsymmetricFresnelKernel ε α 1 x t +
        (1 - p) * abelAsymmetricFresnelKernel ε α 0 x t := by
    have h_int_sub : Integrable
        (fun γ : ℝ ↦ Real.exp (-ε * |γ| ^ α * t) * Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)))
        volume := by
      refine (integrable_abelAsymmetricBasisIntegrand hε hα.le (-x) ht).congr
        (Eventually.of_forall fun γ ↦ ?_)
      dsimp only
      have hcos : Real.cos (γ * (-x) + Real.sign γ * (|γ| ^ α * t)) =
          Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)) := by
        rw [← Real.cos_neg]; congr 1; ring
      rw [hcos]
    have h_int_add := integrable_abelAsymmetricBasisIntegrand hε hα.le x ht
    rw [abelAsymmetricFresnelKernel_def, abelAsymmetricFresnelKernel_def,
      abelAsymmetricFresnelKernel_def]
    have hcongr1 :
        (∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) *
          ((1 : ℝ) * Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)) +
            (1 - 1) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t)))) =
        ∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) * Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)) := by
      refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      ring
    have hcongr0 :
        (∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) *
          ((0 : ℝ) * Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)) +
            (1 - 0) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t)))) =
        ∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t)) := by
      refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      ring
    have hcongrp :
        (∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) *
          (p * Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)) +
            (1 - p) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t)))) =
        p * (∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) *
              Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t))) +
          (1 - p) * (∫ γ : ℝ, Real.exp (-ε * |γ| ^ α * t) *
              Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t))) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (h_int_sub.const_mul p) (h_int_add.const_mul (1 - p))]
      refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      ring
    rw [hcongr1, hcongr0, hcongrp]
    ring
  rw [hlin, h1_eval, h0_eval (-x), h0_eval x]
  ring

/-- Convergence of the Abel-damped asymmetric Fresnel Fourier integral to the asymmetric
generalized Airy kernel as $\varepsilon \to 0^+$ for `1 < α`, `p x : ℝ`, and `0 < t`:
$$\lim_{\varepsilon \to 0^+} u_{2\alpha, p}^{(\varepsilon)}(x, t) = u_{2\alpha, p}(x, t).$$ -/
theorem tendsto_abelAsymmetricFresnelKernel
    {α : ℝ} (hα : 1 < α) (p x : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ abelAsymmetricFresnelKernel ε α p x t) (𝓝[>] 0)
      (𝓝 (asymmetricFractionalAiryKernel α p x t)) := by
  have h1 := ((tendsto_integral_exp_neg_cos_fractionalAiry hα (-x / (α * t) ^ (1 / α))).const_mul
    (Real.pi)⁻¹).const_mul p
  have h2 := ((tendsto_integral_exp_neg_cos_fractionalAiry hα (x / (α * t) ^ (1 / α))).const_mul
    (Real.pi)⁻¹).const_mul (1 - p)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [inv_mul_cancel_left₀ hpi] at h1 h2
  have hsum := (h1.add h2).const_mul ((α * t) ^ (1 / α))⁻¹
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (abelAsymmetricFresnelKernel_eq_airy_damped hε hα ht).symm

/-- Odd-index sign identity $(-1)^{2r+1} = -1$ governing the odd-order solutions in Section 2
Eqs. (17) & (19). -/
theorem odd_natCast_neg_one_pow (r : ℕ) : (-1 : ℂ) ^ (2 * r + 1) = -1 := by
  rw [pow_succ, pow_mul]
  norm_num

/-- Even-index sign identity $(-1)^{2r} = 1$ governing the even-order solutions in Section 2
Eqs. (17)–(18). -/
theorem even_natCast_neg_one_pow (r : ℕ) : (-1 : ℂ) ^ (2 * r) = 1 := by
  rw [pow_mul]
  norm_num

/-! ### Distributional Schwartz-Space Solutions to the Cauchy Problems -/

/-- Tempered distribution pairing $\langle u_{2\alpha, p}(\cdot, t), \varphi \rangle$ of the
asymmetric Fresnel kernel with a Schwartz test function $\varphi \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ via Fourier duality:
$$\langle u_{2\alpha, p}(\cdot, t), \varphi \rangle =
\frac{1}{2\pi} \int_{-\infty}^{+\infty}
  \widehat{u}_{2\alpha, p}(\gamma, t)\,\widehat{\varphi}(\gamma)\,\mathrm{d}\gamma.$$ -/
noncomputable def fresnelSchwartzPairing (α p t : ℝ) (φ : 𝓢(ℝ, ℂ)) : ℂ :=
  (2 * Real.pi)⁻¹ *
    ∫ γ : ℝ, asymmetricFresnelCharFun α p γ t * angularFourier (φ : ℝ → ℂ) γ

/-- Definitional unfolding of `fresnelSchwartzPairing`. -/
theorem fresnelSchwartzPairing_def (α p t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    fresnelSchwartzPairing α p t φ =
      (2 * Real.pi)⁻¹ *
        ∫ γ : ℝ, asymmetricFresnelCharFun α p γ t * angularFourier (φ : ℝ → ℂ) γ :=
  rfl

/-- Tempered distribution pairing $\langle u_{2\alpha}(\cdot, t), \varphi \rangle$ of the
symmetric Fresnel kernel ($p = 1/2$) with a Schwartz test function $\varphi \in
\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
noncomputable def symmetricFresnelSchwartzPairing (α t : ℝ) (φ : 𝓢(ℝ, ℂ)) : ℂ :=
  fresnelSchwartzPairing α (1 / 2) t φ

/-- Definitional unfolding of `symmetricFresnelSchwartzPairing`. -/
theorem symmetricFresnelSchwartzPairing_def (α t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    symmetricFresnelSchwartzPairing α t φ = fresnelSchwartzPairing α (1 / 2) t φ :=
  rfl

/-- Integral formula for `symmetricFresnelSchwartzPairing` in terms of
`symmetricFresnelCharFun` for $\alpha > 0$. -/
theorem symmetricFresnelSchwartzPairing_eq_integral {α : ℝ} (hα : 0 < α) (t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    symmetricFresnelSchwartzPairing α t φ =
      (2 * Real.pi)⁻¹ *
        ∫ γ : ℝ, symmetricFresnelCharFun α γ t * angularFourier (φ : ℝ → ℂ) γ := by
  rw [symmetricFresnelSchwartzPairing_def, fresnelSchwartzPairing_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [asymmetricFresnelCharFun_half hα γ t]

private lemma integrable_rpow_abs_mul_angularFourier_local {β : ℝ} (hβ : 0 ≤ β) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun γ : ℝ ↦ ((|γ| ^ β : ℝ) : ℂ) * angularFourier (φ : ℝ → ℂ) γ) volume := by
  let k : ℕ := ⌈β⌉₊ + 2
  let ψhat : 𝓢(ℝ, ℂ) := 𝓕 φ
  let S : ℝ := 2 ^ k * ((Finset.Iic (k, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψhat
  have hS_nn : 0 ≤ S := by positivity
  have hf_int : Integrable (fun ξ : ℝ ↦ ((|ξ| ^ β : ℝ) : ℂ) * 𝓕 (φ : ℝ → ℂ) ξ) volume := by
    have hdom : Integrable (fun ξ : ℝ ↦ S * (1 + ‖ξ‖) ^ (-2 : ℝ)) volume :=
      (integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul S
    have hm : AEStronglyMeasurable (fun ξ : ℝ ↦ ((|ξ| ^ β : ℝ) : ℂ) * 𝓕 (φ : ℝ → ℂ) ξ) volume :=
      ((Complex.continuous_ofReal.comp (continuous_abs.rpow_const fun _ ↦ Or.inr hβ)).mul
        (ψhat.continuous.congr (fun ξ ↦ by rw [SchwartzMap.fourier_coe]))).aestronglyMeasurable
    refine hdom.mono' hm (Eventually.of_forall fun ξ ↦ ?_)
    have hpos : 0 < 1 + ‖ξ‖ := by positivity
    have hdec := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
      le_rfl le_rfl ψhat ξ
    simp only [norm_iteratedFDeriv_zero] at hdec
    rw [SchwartzMap.fourier_coe] at hdec
    have hpow_le : |ξ| ^ β ≤ (1 + ‖ξ‖) ^ ⌈β⌉₊ := by
      have h1 : |ξ| ≤ 1 + ‖ξ‖ := by rw [Real.norm_eq_abs]; linarith
      calc |ξ| ^ β ≤ (1 + ‖ξ‖) ^ β := Real.rpow_le_rpow (abs_nonneg ξ) h1 hβ
        _ ≤ (1 + ‖ξ‖) ^ (⌈β⌉₊ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) (Nat.le_ceil β)
        _ = (1 + ‖ξ‖) ^ ⌈β⌉₊ := Real.rpow_natCast _ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _),
      Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2)]
    calc |ξ| ^ β * ‖𝓕 (φ : ℝ → ℂ) ξ‖ * (1 + ‖ξ‖) ^ 2
        ≤ (1 + ‖ξ‖) ^ ⌈β⌉₊ * ‖𝓕 (φ : ℝ → ℂ) ξ‖ * (1 + ‖ξ‖) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) (by positivity)
      _ = (1 + ‖ξ‖) ^ k * ‖𝓕 (φ : ℝ → ℂ) ξ‖ := by dsimp [k]; rw [pow_add]; ring
      _ ≤ S := hdec
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ((hf_int.comp_mul_left' (inv_ne_zero hpi)).const_mul (((2 * Real.pi) ^ β : ℝ) : ℂ)).congr
    (Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [angularFourier_eq_fourier, ← div_eq_inv_mul,
    show |γ| = (2 * Real.pi) * |γ / (2 * Real.pi)| by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_div_cancel₀ _ hpi],
    Real.mul_rpow (by positivity) (abs_nonneg _)]
  push_cast
  ring

private lemma integrable_angularFourier_schwartz (φ : 𝓢(ℝ, ℂ)) :
    Integrable (angularFourier (φ : ℝ → ℂ)) volume := by
  have h0 := integrable_rpow_abs_mul_angularFourier_local le_rfl φ
  refine h0.congr (Eventually.of_forall fun γ ↦ ?_)
  simp

private lemma measurable_asymmetricFresnelCharFun {α : ℝ} (hα : 0 < α) (p s : ℝ) :
    Measurable fun γ : ℝ ↦ asymmetricFresnelCharFun α p γ s := by
  have hsgn : Measurable fun γ : ℝ ↦ (Real.sign γ : ℂ) :=
    Complex.continuous_ofReal.measurable.comp measurable_real_sign
  have hrpow : Measurable fun γ : ℝ ↦ ((|γ| ^ α * s : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).mul continuous_const).measurable
  have harg : Measurable fun γ : ℝ ↦ Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ) :=
    (measurable_const.mul hsgn).mul hrpow
  unfold asymmetricFresnelCharFun
  exact (measurable_const.mul (Complex.continuous_exp.measurable.comp harg)).add
    (measurable_const.mul (Complex.continuous_exp.measurable.comp harg.neg))

private lemma measurable_deriv_asymmetricFresnelCharFun {α : ℝ} (hα : 0 < α) (p s : ℝ) :
    Measurable fun γ : ℝ ↦ deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) s := by
  have heq : (fun γ : ℝ ↦ deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) s) =
      fun γ : ℝ ↦
        (p : ℂ) * (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ)) -
          ((1 - p : ℝ) : ℂ) * (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ))) := by
    ext γ; exact (hasDerivAt_asymmetricFresnelCharFun α p γ s).deriv
  have hsgn : Measurable fun γ : ℝ ↦ (Real.sign γ : ℂ) :=
    Complex.continuous_ofReal.measurable.comp measurable_real_sign
  have hrpow : Measurable fun γ : ℝ ↦ ((|γ| ^ α : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).measurable
  have hrpows : Measurable fun γ : ℝ ↦ ((|γ| ^ α * s : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).mul continuous_const).measurable
  have hω : Measurable fun γ : ℝ ↦ Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ) :=
    (measurable_const.mul hsgn).mul hrpow
  have harg : Measurable fun γ : ℝ ↦ Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ) :=
    (measurable_const.mul hsgn).mul hrpows
  rw [heq]
  exact ((measurable_const.mul hω).mul (Complex.continuous_exp.measurable.comp harg)).sub
    ((measurable_const.mul hω).mul (Complex.continuous_exp.measurable.comp harg.neg))

private lemma norm_deriv_asymmetricFresnelCharFun_le (p α γ s : ℝ) :
    ‖deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) s‖ ≤ (|p| + |1 - p|) * |γ| ^ α := by
  rw [(hasDerivAt_asymmetricFresnelCharFun α p γ s).deriv]
  have hω_norm : ‖Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)‖ ≤ |γ| ^ α := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg γ) _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg γ) _) (abs_real_sign_le_one γ)
  calc ‖(p : ℂ) * (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ)) -
        ((1 - p : ℝ) : ℂ) * (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ)))‖
      ≤ ‖(p : ℂ) * (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ))‖ +
          ‖((1 - p : ℝ) : ℂ) * (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ)))‖ :=
        norm_sub_le _ _
    _ = |p| * ‖Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)‖ +
          |1 - p| * ‖Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)‖ := by
        have h1 : ‖(p : ℂ) * (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ))‖ =
            |p| * ‖Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, fresnel_phase_eq_ofReal_mul_I,
            Complex.norm_exp_ofReal_mul_I, mul_one]; rfl
        have h2 : ‖((1 - p : ℝ) : ℂ) * (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * s : ℝ) : ℂ)))‖ =
            |1 - p| * ‖Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, neg_fresnel_phase_eq_ofReal_mul_I,
            Complex.norm_exp_ofReal_mul_I, mul_one]; rfl
        rw [h1, h2]
    _ ≤ |p| * |γ| ^ α + |1 - p| * |γ| ^ α := by gcongr
    _ = (|p| + |1 - p|) * |γ| ^ α := by ring

/-- Spatial pairing bridge (symmetric case): for every $\alpha > 1$, $t > 0$, and Schwartz test
function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, the spatial integral of $\varphi$
against the Abel-damped kernel $u_{2\alpha}^{(\varepsilon)}(\cdot, t)$ converges as
$\varepsilon \to 0^+$ to `symmetricFresnelSchwartzPairing α t φ`:
$$\lim_{\varepsilon \to 0^+} \int_{-\infty}^{+\infty} u_{2\alpha}^{(\varepsilon)}(x, t)\,
  \varphi(x)\,\mathrm{d}x = \langle u_{2\alpha}(\cdot, t), \varphi \rangle.$$ -/
theorem tendsto_integral_abelSymmetricFresnelKernel_mul
    {α : ℝ} (hα : 1 < α) {t : ℝ} (ht : 0 < t) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, (abelSymmetricFresnelKernel ε α x t : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 (symmetricFresnelSchwartzPairing α t φ)) := by
  have hα_pos : 0 < α := by linarith
  have h_eq : ∀ ε : ℝ, 0 < ε →
      (∫ x : ℝ, (abelSymmetricFresnelKernel ε α x t : ℂ) * φ x) =
        (2 * Real.pi)⁻¹ * ∫ γ : ℝ,
          ((Real.exp (-ε * |γ| ^ α * t) : ℝ) : ℂ) *
            symmetricFresnelCharFun α γ t * angularFourier (φ : ℝ → ℂ) γ := by
    intro ε hε
    let g : ℝ → ℝ := fun γ ↦ Real.exp (-ε * |γ| ^ α * t) * Real.cos (|γ| ^ α * t)
    have hprod_int : Integrable
        (Function.uncurry fun x γ : ℝ ↦ ((g γ * Real.cos (γ * x) : ℝ) : ℂ) * φ x)
        (volume.prod volume) := by
      have hdom : Integrable
          (Function.uncurry fun x γ : ℝ ↦ Real.exp (-ε * |γ| ^ α * t) * ‖φ x‖)
          (volume.prod volume) := by
        have h0 := φ.integrable.norm.mul_prod (μ := volume) (ν := volume)
          (integrable_exp_neg_mul_rpow_abs (mul_pos hε ht) hα.le)
        refine h0.congr (Eventually.of_forall fun ⟨x, γ⟩ ↦ ?_)
        dsimp [Function.uncurry]
        ring
      have hm : AEStronglyMeasurable
          (Function.uncurry fun x γ : ℝ ↦ ((g γ * Real.cos (γ * x) : ℝ) : ℂ) * φ x)
          (volume.prod volume) :=
        ((Complex.continuous_ofReal.comp
            ((((Real.continuous_exp.comp
                ((continuous_const.mul
                  (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le)).mul continuous_const)).mul
              (Real.continuous_cos.comp
                ((continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le).mul continuous_const))).comp
              continuous_snd).mul
            (Real.continuous_cos.comp (continuous_snd.mul continuous_fst)))).mul
          (φ.continuous.comp continuous_fst)).aestronglyMeasurable
      refine hdom.mono' hm (Eventually.of_forall fun ⟨x, γ⟩ ↦ ?_)
      dsimp [Function.uncurry, g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hc1 : |Real.cos (|γ| ^ α * t)| ≤ 1 := Real.abs_cos_le_one _
      have hc2 : |Real.cos (γ * x)| ≤ 1 := Real.abs_cos_le_one _
      calc Real.exp (-ε * |γ| ^ α * t) * |Real.cos (|γ| ^ α * t)| * |Real.cos (γ * x)| * ‖φ x‖
          ≤ Real.exp (-ε * |γ| ^ α * t) * 1 * 1 * ‖φ x‖ := by gcongr
        _ = Real.exp (-ε * |γ| ^ α * t) * ‖φ x‖ := by ring
    have hfubini :
        (∫ x : ℝ, (abelSymmetricFresnelKernel ε α x t : ℂ) * φ x) =
          (2 * Real.pi)⁻¹ * ∫ γ : ℝ, (g γ : ℂ) * ∫ x : ℝ, (Real.cos (γ * x) : ℂ) * φ x := by
      have h1 : (∫ x : ℝ, (abelSymmetricFresnelKernel ε α x t : ℂ) * φ x) =
          (2 * Real.pi)⁻¹ * ∫ x : ℝ, ∫ γ : ℝ, ((g γ * Real.cos (γ * x) : ℝ) : ℂ) * φ x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [abelSymmetricFresnelKernel_def, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_mul, Complex.ofReal_ofNat, ← integral_complex_ofReal,
          mul_assoc, ← integral_mul_const]
      rw [h1, integral_integral_swap hprod_int]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      dsimp only
      have hrew : (fun x : ℝ ↦ ((g γ * Real.cos (γ * x) : ℝ) : ℂ) * φ x) =
          fun x : ℝ ↦ (g γ : ℂ) * ((Real.cos (γ * x) : ℂ) * φ x) := by
        ext x; push_cast; ring
      rw [hrew, integral_const_mul]
    rw [hfubini]
    congr 1
    have hcos_four : ∀ γ : ℝ,
        (∫ x : ℝ, (Real.cos (γ * x) : ℂ) * φ x) =
          (1 / 2 : ℂ) * (angularFourier (φ : ℝ → ℂ) γ + angularFourier (φ : ℝ → ℂ) (-γ)) :=
      fun γ ↦ by
        have hint1 : Integrable (fun x : ℝ ↦
            Complex.exp (-(Complex.I * (γ : ℂ) * (x : ℂ))) * φ x) volume := by
          refine φ.integrable.norm.mono'
            ((Continuous.aestronglyMeasurable (by fun_prop)).mul
              φ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
          rw [norm_mul, show -(Complex.I * (γ : ℂ) * (x : ℂ)) =
            ((-(γ * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
        have hint2 : Integrable (fun x : ℝ ↦
            Complex.exp (-(Complex.I * ((-γ : ℝ) : ℂ) * (x : ℂ))) * φ x) volume := by
          refine φ.integrable.norm.mono'
            ((Continuous.aestronglyMeasurable (by fun_prop)).mul
              φ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
          rw [norm_mul, show -(Complex.I * ((-γ : ℝ) : ℂ) * (x : ℂ)) =
            ((γ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [angularFourier_def, angularFourier_def, ← integral_add hint1 hint2,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have h1 : -(Complex.I * (γ : ℂ) * (x : ℂ)) =
            ((-(γ * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have h2 : -(Complex.I * ((-γ : ℝ) : ℂ) * (x : ℂ)) =
            ((γ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
    have heven_swap :
        (∫ γ : ℝ, (g γ : ℂ) * angularFourier (φ : ℝ → ℂ) (-γ)) =
          ∫ γ : ℝ, (g γ : ℂ) * angularFourier (φ : ℝ → ℂ) γ := by
      have hcomp := (Measure.measurePreserving_neg volume).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun γ : ℝ ↦ (g γ : ℂ) * angularFourier (φ : ℝ → ℂ) γ)
      rw [← hcomp]
      refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      dsimp only [Function.comp_apply, MeasurableEquiv.neg_apply]
      have hg_even : g (-γ) = g γ := by dsimp [g]; rw [abs_neg]
      rw [hg_even]
    have h_int_pos : Integrable (fun γ : ℝ ↦ (g γ : ℂ) * angularFourier (φ : ℝ → ℂ) γ) volume := by
      refine (integrable_angularFourier_schwartz φ).norm.mono'
        (((Complex.continuous_ofReal.comp
            ((Real.continuous_exp.comp
              ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le)).mul
                continuous_const)).mul
              (Real.continuous_cos.comp
                ((continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le).mul
                  continuous_const)))).mul
          (continuous_angularFourier φ.integrable)).aestronglyMeasurable)
        (Eventually.of_forall fun γ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hge : Real.exp (-ε * |γ| ^ α * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ ε * |γ| ^ α * t := by positivity
        linarith
      calc Real.exp (-ε * |γ| ^ α * t) * |Real.cos (|γ| ^ α * t)| * ‖angularFourier (φ : ℝ → ℂ) γ‖
          ≤ 1 * 1 * ‖angularFourier (φ : ℝ → ℂ) γ‖ := by gcongr; exact Real.abs_cos_le_one _
        _ = ‖angularFourier (φ : ℝ → ℂ) γ‖ := by ring
    have h_int_neg :
        Integrable (fun γ : ℝ ↦ (g γ : ℂ) * angularFourier (φ : ℝ → ℂ) (-γ)) volume := by
      have hcomp := (Measure.measurePreserving_neg volume).integrable_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (g := fun γ : ℝ ↦ (g γ : ℂ) * angularFourier (φ : ℝ → ℂ) γ)
      refine (hcomp.mpr h_int_pos).congr (Eventually.of_forall fun γ ↦ ?_)
      dsimp only [Function.comp_apply, MeasurableEquiv.neg_apply]
      have hg_even : g (-γ) = g γ := by dsimp [g]; rw [abs_neg]
      rw [hg_even]
    have hrew : (fun γ : ℝ ↦ (g γ : ℂ) * ∫ x : ℝ, (Real.cos (γ * x) : ℂ) * φ x) =
        fun γ : ℝ ↦ (1 / 2 : ℂ) *
          ((g γ : ℂ) * angularFourier (φ : ℝ → ℂ) γ +
            (g γ : ℂ) * angularFourier (φ : ℝ → ℂ) (-γ)) := by
      ext γ; rw [hcos_four γ]; ring
    simp only [hrew]
    rw [integral_const_mul, integral_add h_int_pos h_int_neg, heven_swap]
    have htwo : (1 / 2 : ℂ) *
        ((∫ γ : ℝ, (g γ : ℂ) * angularFourier (φ : ℝ → ℂ) γ) +
          ∫ γ : ℝ, (g γ : ℂ) * angularFourier (φ : ℝ → ℂ) γ) =
        ∫ γ : ℝ, (g γ : ℂ) * angularFourier (φ : ℝ → ℂ) γ := by ring
    rw [htwo]
    refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
    dsimp [g]; rw [symmetricFresnelCharFun_def]; push_cast; ring
  rw [symmetricFresnelSchwartzPairing_eq_integral hα_pos t φ, Complex.ofReal_inv]
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ γ : ℝ,
      ((Real.exp (-ε * |γ| ^ α * t) : ℝ) : ℂ) *
        symmetricFresnelCharFun α γ t * angularFourier (φ : ℝ → ℂ) γ)
      (𝓝[>] 0)
      (𝓝 (∫ γ : ℝ, symmetricFresnelCharFun α γ t * angularFourier (φ : ℝ → ℂ) γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun γ : ℝ ↦ ‖angularFourier (φ : ℝ → ℂ) γ‖) ?_ ?_
      (integrable_angularFourier_schwartz φ).norm ?_
    · refine Eventually.of_forall fun ε ↦ ?_
      exact (((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le)).mul
              continuous_const))).mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp
            ((continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le).mul continuous_const)))).mul
        (continuous_angularFourier φ.integrable)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine Eventually.of_forall fun γ ↦ ?_
      rw [norm_mul, norm_mul, symmetricFresnelCharFun_def, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
      have hge : Real.exp (-ε * |γ| ^ α * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ ε * |γ| ^ α * t := by positivity
        linarith
      calc Real.exp (-ε * |γ| ^ α * t) * |Real.cos (|γ| ^ α * t)| * ‖angularFourier (φ : ℝ → ℂ) γ‖
          ≤ 1 * 1 * ‖angularFourier (φ : ℝ → ℂ) γ‖ := by gcongr; exact Real.abs_cos_le_one _
        _ = ‖angularFourier (φ : ℝ → ℂ) γ‖ := by ring
    · refine Eventually.of_forall fun γ ↦ ?_
      have hexp0 : Tendsto (fun ε : ℝ ↦ ((Real.exp (-ε * |γ| ^ α * t) : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 1) := by
        have hlin : Tendsto (fun ε : ℝ ↦ -ε * |γ| ^ α * t) (𝓝[>] 0) (𝓝 0) := by
          have hcont_lin : Continuous fun ε : ℝ ↦ -ε * |γ| ^ α * t :=
            (continuous_id.neg.mul continuous_const).mul continuous_const
          simpa using (hcont_lin.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        have hcomp : Tendsto (fun ε : ℝ ↦ ((Real.exp (-ε * |γ| ^ α * t) : ℝ) : ℂ))
            (𝓝[>] 0) (𝓝 (((Real.exp 0 : ℝ) : ℂ))) :=
          (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp hlin
        simpa only [Real.exp_zero, Complex.ofReal_one] using hcomp
      simpa using (hexp0.mul_const (symmetricFresnelCharFun α γ t)).mul_const
        (angularFourier (φ : ℝ → ℂ) γ)
  refine (hlim.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [h_eq ε hε, Complex.ofReal_inv]

/-- First time derivative of `fresnelSchwartzPairing α p t φ` for $\alpha > 0$ by differentiation
under the integral sign against Schwartz rapid decay. -/
theorem hasDerivAt_fresnelSchwartzPairing {α : ℝ} (hα : 0 < α) (p t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun s : ℝ ↦ fresnelSchwartzPairing α p s φ)
      ((2 * Real.pi)⁻¹ *
        ∫ γ : ℝ, deriv (fun s : ℝ ↦ asymmetricFresnelCharFun α p γ s) t *
          angularFourier (φ : ℝ → ℂ) γ) t := by
  let Cp : ℝ := |p| + |1 - p|
  let bound : ℝ → ℝ := fun γ ↦ Cp * (|γ| ^ α * ‖angularFourier (φ : ℝ → ℂ) γ‖)
  have hbound_int : Integrable bound volume := by
    have h0 := (integrable_rpow_abs_mul_angularFourier_local hα.le φ).norm.const_mul Cp
    refine h0.congr (Eventually.of_forall fun γ ↦ ?_)
    dsimp [bound]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg γ) _)]
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable
      (fun γ : ℝ ↦ asymmetricFresnelCharFun α p γ s * angularFourier (φ : ℝ → ℂ) γ) volume :=
    fun s ↦ ((measurable_asymmetricFresnelCharFun hα p s).mul
      (continuous_angularFourier φ.integrable).measurable).aestronglyMeasurable
  have hF_int : Integrable
      (fun γ : ℝ ↦ asymmetricFresnelCharFun α p γ t * angularFourier (φ : ℝ → ℂ) γ) volume := by
    refine ((integrable_angularFourier_schwartz φ).norm.const_mul Cp).mono' (hF_meas t)
      (Eventually.of_forall fun γ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_asymmetricFresnelCharFun_le_abs p α γ t) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable
      (fun γ : ℝ ↦ deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) t *
        angularFourier (φ : ℝ → ℂ) γ) volume :=
    ((measurable_deriv_asymmetricFresnelCharFun hα p t).mul
      (continuous_angularFourier φ.integrable).measurable).aestronglyMeasurable
  have h_bound : ∀ᵐ γ ∂volume, ∀ s ∈ (univ : Set ℝ),
      ‖deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) s *
        angularFourier (φ : ℝ → ℂ) γ‖ ≤ bound γ := by
    refine Eventually.of_forall fun γ s _ ↦ ?_
    rw [norm_mul]
    calc ‖deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) s‖ *
            ‖angularFourier (φ : ℝ → ℂ) γ‖
        ≤ (Cp * |γ| ^ α) * ‖angularFourier (φ : ℝ → ℂ) γ‖ :=
          mul_le_mul_of_nonneg_right (norm_deriv_asymmetricFresnelCharFun_le p α γ s)
            (norm_nonneg _)
      _ = bound γ := by dsimp [bound]; ring
  have h_diff : ∀ᵐ γ ∂volume, ∀ s ∈ (univ : Set ℝ),
      HasDerivAt (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u * angularFourier (φ : ℝ → ℂ) γ)
        (deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) s *
          angularFourier (φ : ℝ → ℂ) γ) s := by
    refine Eventually.of_forall fun γ s _ ↦ ?_
    rw [(hasDerivAt_asymmetricFresnelCharFun α p γ s).deriv]
    exact (hasDerivAt_asymmetricFresnelCharFun α p γ s).mul_const (angularFourier (φ : ℝ → ℂ) γ)
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff
  have hres := hint_deriv.2.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  simpa only [fresnelSchwartzPairing_def, Complex.ofReal_inv] using hres

/-- Continuity of $t \mapsto \langle u_{2\alpha, p}(\cdot, t), \varphi \rangle$ for $\alpha > 0$. -/
theorem continuous_fresnelSchwartzPairing {α : ℝ} (hα : 0 < α) (p : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Continuous fun t : ℝ ↦ fresnelSchwartzPairing α p t φ :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_fresnelSchwartzPairing hα p t φ).differentiableAt.continuousAt

/-- Dirac initial condition $u_{2\alpha, p}(\cdot, 0) = \delta_0$ tested against any Schwartz
function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$:
$$\langle u_{2\alpha, p}(\cdot, 0), \varphi \rangle = \varphi(0).$$ -/
theorem fresnelSchwartzPairing_zero_time (α p : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    fresnelSchwartzPairing α p 0 φ = φ 0 := by
  rw [fresnelSchwartzPairing_def]
  have hrew : (fun γ : ℝ ↦ asymmetricFresnelCharFun α p γ 0 * angularFourier (φ : ℝ → ℂ) γ) =
      fun γ : ℝ ↦ 𝓕 (φ : ℝ → ℂ) (γ / (2 * Real.pi)) := by
    ext γ
    rw [asymmetricFresnelCharFun_zero_time, one_mul, angularFourier_eq_fourier]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [hrew, Measure.integral_comp_div (𝓕 (φ : ℝ → ℂ)) (2 * Real.pi),
    abs_of_pos hpi, Complex.real_smul]
  have hpic : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hpic, one_mul]
  have hF_int : Integrable (𝓕 (φ : ℝ → ℂ)) volume := by
    have heq : 𝓕 (φ : ℝ → ℂ) = ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) :=
      (SchwartzMap.fourier_coe φ).symm
    rw [heq]
    exact (𝓕 φ).integrable
  have hinv := φ.integrable.fourierInv_fourier_eq hF_int φ.continuous.continuousAt (v := 0)
  rw [← hinv, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp

/-- Limit $t \to 0^+$ of $\langle u_{2\alpha, p}(\cdot, t), \varphi \rangle = \varphi(0)$
for $\alpha > 0$. -/
theorem tendsto_fresnelSchwartzPairing_zero {α : ℝ} (hα : 0 < α) (p : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun t : ℝ ↦ fresnelSchwartzPairing α p t φ) (𝓝[>] 0) (𝓝 (φ 0)) := by
  rw [← fresnelSchwartzPairing_zero_time α p φ]
  exact (continuous_fresnelSchwartzPairing hα p φ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Initial zero-velocity condition $\partial_t \langle u_{2\alpha}(\cdot, 0), \varphi \rangle = 0$
for the symmetric Fresnel distribution ($p = 1/2$, $\alpha > 0$). -/
theorem hasDerivAt_symmetricFresnelSchwartzPairing_zero
    {α : ℝ} (hα : 0 < α) (φ : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun t : ℝ ↦ symmetricFresnelSchwartzPairing α t φ) 0 0 := by
  have hfun : (fun t : ℝ ↦ symmetricFresnelSchwartzPairing α t φ) =
      fun t : ℝ ↦ fresnelSchwartzPairing α (1 / 2) t φ := rfl
  rw [hfun]
  convert hasDerivAt_fresnelSchwartzPairing hα (1 / 2) 0 φ using 1
  have hzero : (fun γ : ℝ ↦ deriv (fun s : ℝ ↦ asymmetricFresnelCharFun α (1 / 2) γ s) 0 *
      angularFourier (φ : ℝ → ℂ) γ) = fun _ ↦ 0 := by
    ext γ
    have hch : (fun s : ℝ ↦ asymmetricFresnelCharFun α (1 / 2) γ s) =
        fun s : ℝ ↦ symmetricFresnelCharFun α γ s :=
      funext (asymmetricFresnelCharFun_half hα γ)
    rw [hch, (hasDerivAt_symmetricFresnelCharFun_zero α γ).deriv, zero_mul]
  rw [hzero, integral_zero, mul_zero]

/-- Second time derivative of `fresnelSchwartzPairing α p t φ` for $\alpha > 0$:
$$\frac{\mathrm{d}^2}{\mathrm{d}t^2} \langle u_{2\alpha, p}(\cdot, t), \varphi \rangle =
  \frac{1}{2\pi} \int_{-\infty}^{+\infty}
    \left(-|\gamma|^{2\alpha} \widehat{u}_{2\alpha, p}(\gamma, t)\right)
    \widehat{\varphi}(\gamma)\,\mathrm{d}\gamma.$$ -/
theorem hasDerivAt_snd_fresnelSchwartzPairing {α : ℝ} (hα : 0 < α) (p t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    HasDerivAt (deriv fun s : ℝ ↦ fresnelSchwartzPairing α p s φ)
      ((2 * Real.pi)⁻¹ *
        ∫ γ : ℝ, (-((|γ| ^ (2 * α) : ℝ) : ℂ) * asymmetricFresnelCharFun α p γ t) *
          angularFourier (φ : ℝ → ℂ) γ) t := by
  let Cp : ℝ := |p| + |1 - p|
  let bound : ℝ → ℝ := fun γ ↦ Cp * (|γ| ^ (2 * α) * ‖angularFourier (φ : ℝ → ℂ) γ‖)
  have hbound_int : Integrable bound volume := by
    have h0 :=
      (integrable_rpow_abs_mul_angularFourier_local (by positivity : 0 ≤ 2 * α) φ).norm.const_mul
        Cp
    refine h0.congr (Eventually.of_forall fun γ ↦ ?_)
    dsimp [bound]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg γ) _)]
  have hderiv_eq : (deriv fun s : ℝ ↦ fresnelSchwartzPairing α p s φ) =
      fun s : ℝ ↦ (2 * Real.pi)⁻¹ *
        ∫ γ : ℝ, deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) s *
          angularFourier (φ : ℝ → ℂ) γ :=
    funext fun s ↦ (hasDerivAt_fresnelSchwartzPairing hα p s φ).deriv
  rw [hderiv_eq]
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable
      (fun γ : ℝ ↦ deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) s *
        angularFourier (φ : ℝ → ℂ) γ) volume :=
    fun s ↦ ((measurable_deriv_asymmetricFresnelCharFun hα p s).mul
      (continuous_angularFourier φ.integrable).measurable).aestronglyMeasurable
  have hF_int : Integrable
      (fun γ : ℝ ↦ deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) t *
        angularFourier (φ : ℝ → ℂ) γ) volume := by
    have hdom1 := (integrable_rpow_abs_mul_angularFourier_local hα.le φ).norm.const_mul Cp
    refine hdom1.mono' (hF_meas t) (Eventually.of_forall fun γ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg γ) _)]
    calc ‖deriv (fun u : ℝ ↦ asymmetricFresnelCharFun α p γ u) t‖ *
            ‖angularFourier (φ : ℝ → ℂ) γ‖
        ≤ (Cp * |γ| ^ α) * ‖angularFourier (φ : ℝ → ℂ) γ‖ :=
          mul_le_mul_of_nonneg_right (norm_deriv_asymmetricFresnelCharFun_le p α γ t)
            (norm_nonneg _)
      _ = Cp * (|γ| ^ α * ‖angularFourier (φ : ℝ → ℂ) γ‖) := by ring
  have hF'_meas : AEStronglyMeasurable
      (fun γ : ℝ ↦ (-((|γ| ^ (2 * α) : ℝ) : ℂ) * asymmetricFresnelCharFun α p γ t) *
        angularFourier (φ : ℝ → ℂ) γ) volume := by
    have hrpow2 : Measurable fun γ : ℝ ↦ -((|γ| ^ (2 * α) : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.measurable.comp
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).measurable).neg
    exact ((hrpow2.mul (measurable_asymmetricFresnelCharFun hα p t)).mul
      (continuous_angularFourier φ.integrable).measurable).aestronglyMeasurable
  have h_bound : ∀ᵐ γ ∂volume, ∀ s ∈ (univ : Set ℝ),
      ‖(-((|γ| ^ (2 * α) : ℝ) : ℂ) * asymmetricFresnelCharFun α p γ s) *
        angularFourier (φ : ℝ → ℂ) γ‖ ≤ bound γ := by
    refine Eventually.of_forall fun γ s _ ↦ ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg γ) _)]
    have h1 := norm_asymmetricFresnelCharFun_le_abs p α γ s
    calc |γ| ^ (2 * α) * ‖asymmetricFresnelCharFun α p γ s‖ * ‖angularFourier (φ : ℝ → ℂ) γ‖
        ≤ |γ| ^ (2 * α) * Cp * ‖angularFourier (φ : ℝ → ℂ) γ‖ := by gcongr
      _ = bound γ := by dsimp [bound]; ring
  have h_diff : ∀ᵐ γ ∂volume, ∀ s ∈ (univ : Set ℝ),
      HasDerivAt
        (fun u : ℝ ↦ deriv (fun v : ℝ ↦ asymmetricFresnelCharFun α p γ v) u *
          angularFourier (φ : ℝ → ℂ) γ)
        ((-((|γ| ^ (2 * α) : ℝ) : ℂ) * asymmetricFresnelCharFun α p γ s) *
          angularFourier (φ : ℝ → ℂ) γ) s :=
    Eventually.of_forall fun γ s _ ↦
      (hasDerivAt_snd_asymmetricFresnelCharFun hα p γ s).mul_const (angularFourier (φ : ℝ → ℂ) γ)
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff
  have hres := hint_deriv.2.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  simpa only [Complex.ofReal_inv] using hres

/-- Space-fractional Riesz Cauchy problem for non-integer order $2\alpha \in (m - 1, m)$
with $\alpha > 0$, $p, t \in \mathbb{R}$, and any Schwartz test function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$:
$$\frac{\mathrm{d}^2}{\mathrm{d}t^2} \langle u_{2\alpha, p}(\cdot, t), \varphi \rangle =
  \frac{1}{2\pi} \int_{-\infty}^{+\infty}
    \widehat{u}_{2\alpha, p}(\gamma, t)\,
    \widehat{\left(\frac{\partial^{2\alpha}\varphi}{\partial |x|^{2\alpha}}\right)}(\gamma)\,
    \mathrm{d}\gamma.$$ -/
theorem hasDerivAt_snd_fresnelSchwartzPairing_rieszWeylDeriv
    {m : ℕ} {α : ℝ} (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < 2 * α) (hhi : 2 * α < (m : ℝ))
    (p t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    HasDerivAt (deriv fun s : ℝ ↦ fresnelSchwartzPairing α p s φ)
      ((2 * Real.pi)⁻¹ *
        ∫ γ : ℝ, asymmetricFresnelCharFun α p γ t *
          angularFourier (rieszWeylDeriv m (2 * α) (φ : ℝ → ℂ)) γ) t := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hα : 0 < α := by linarith
  convert hasDerivAt_snd_fresnelSchwartzPairing hα p t φ using 2
  refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [angularFourier_rieszWeylDeriv_schwartz hm hlo hhi φ γ]
  ring

private lemma derivCLM_iterate_apply_local (k : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (((SchwartzMap.derivCLM ℂ ℂ)^[k] φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x =
      iteratedDeriv k (φ : ℝ → ℂ) x := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (SchwartzMap.derivCLM ℂ ℂ φ), iteratedDeriv_succ']
    rfl

/-- Higher-order integer rod Cauchy problem for every integer $n \ge 1$, $t \in \mathbb{R}$, and
Schwartz test function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$:
$$\frac{\mathrm{d}^2}{\mathrm{d}t^2} \langle u_{2n}(\cdot, t), \varphi \rangle =
  (-1)^{n+1} \langle u_{2n}(\cdot, t), \varphi^{(2n)} \rangle.$$ -/
theorem hasDerivAt_snd_symmetricFresnelSchwartzPairing_even_nat
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    HasDerivAt (deriv fun s : ℝ ↦ symmetricFresnelSchwartzPairing (n : ℝ) s φ)
      ((-1 : ℂ) ^ (n + 1) *
        symmetricFresnelSchwartzPairing (n : ℝ) t ((SchwartzMap.derivCLM ℂ ℂ)^[2 * n] φ)) t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let φ2n : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℂ ℂ)^[2 * n] φ
  have hφ2n_coe : (φ2n : ℝ → ℂ) = iteratedDeriv (2 * n) (φ : ℝ → ℂ) :=
    funext (derivCLM_iterate_apply_local (2 * n) φ)
  have hfour2n : ∀ γ : ℝ,
      (-1 : ℂ) ^ (n + 1) * angularFourier (φ2n : ℝ → ℂ) γ =
        -((|γ| ^ (2 * (n : ℝ)) : ℝ) : ℂ) * angularFourier (φ : ℝ → ℂ) γ := by
    intro γ
    have hiter_int : ∀ (k : ℕ), (k : ℕ∞) ≤ (⊤ : ℕ∞) →
        Integrable (iteratedDeriv k (φ : ℝ → ℂ)) volume := by
      intro k _
      let ψk : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℂ ℂ)^[k] φ
      have hψ : (ψk : ℝ → ℂ) = iteratedDeriv k (φ : ℝ → ℂ) :=
        funext (derivCLM_iterate_apply_local k φ)
      rw [← hψ]
      exact ψk.integrable
    have hfour_iter := congrFun (Real.fourier_iteratedDeriv (f := (φ : ℝ → ℂ))
      (N := (⊤ : ℕ∞)) (n := 2 * n) (φ.smooth ⊤) hiter_int le_top) (γ / (2 * Real.pi))
    rw [hφ2n_coe, angularFourier_eq_fourier, angularFourier_eq_fourier, hfour_iter, smul_eq_mul]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hpow_I : (Complex.I * (γ : ℂ)) ^ (2 * n) = (-1 : ℂ) ^ n * (γ : ℂ) ^ (2 * n) := by
      rw [mul_pow, pow_mul, Complex.I_sq, pow_mul]
    have h_abs : ((|γ| ^ (2 * (n : ℝ)) : ℝ) : ℂ) = (γ : ℂ) ^ (2 * n) := by
      rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul, sq_abs, ← pow_mul, Complex.ofReal_pow]
    rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((γ / (2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * (γ : ℂ) by push_cast; field_simp [hpi],
      hpow_I, h_abs, pow_succ (-1 : ℂ) n]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(γ : ℂ) ^ (2 * n) * 𝓕 (φ : ℝ → ℂ) (γ / (2 * Real.pi))) * hsq
  have hfun : (fun s : ℝ ↦ symmetricFresnelSchwartzPairing (n : ℝ) s φ) =
      fun s : ℝ ↦ fresnelSchwartzPairing (n : ℝ) (1 / 2) s φ := rfl
  rw [hfun]
  convert hasDerivAt_snd_fresnelSchwartzPairing hn_pos (1 / 2) t φ using 1
  rw [symmetricFresnelSchwartzPairing_def, fresnelSchwartzPairing_def]
  have hpull :
      (-1 : ℂ) ^ (n + 1) *
        ((2 * Real.pi)⁻¹ *
          ∫ γ : ℝ, asymmetricFresnelCharFun (n : ℝ) (1 / 2) γ t *
            angularFourier (φ2n : ℝ → ℂ) γ) =
        (2 * Real.pi)⁻¹ *
          ∫ γ : ℝ, asymmetricFresnelCharFun (n : ℝ) (1 / 2) γ t *
            ((-1 : ℂ) ^ (n + 1) * angularFourier (φ2n : ℝ → ℂ) γ) := by
    rw [Complex.ofReal_inv, ← mul_assoc,
      ← integral_const_mul ((-1 : ℂ) ^ (n + 1) * ((2 * Real.pi : ℝ) : ℂ)⁻¹),
      ← integral_const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)]
    refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
    dsimp only
    ring
  rw [hpull]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [hfour2n γ]
  ring

end Papers.arxiv_2212_06913

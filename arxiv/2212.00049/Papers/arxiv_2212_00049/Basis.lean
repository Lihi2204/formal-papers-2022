module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Dorostkar, Ahmad Sabihi, "Fourier
   Series in Fractional Dimensional Space", arXiv:2212.00049 (v1),
   https://arxiv.org/abs/2212.00049. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.FractionalCalculus.WeylDifferintegral

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional-Order Trigonometric Basis Functions and Weyl Fractional Derivatives

Formalization of Section 2 (Definitions 1–2, Lemma 1, and trigonometric orthogonality relations)
of Ali Dorostkar and Ahmad Sabihi, *Fourier Series in Fractional Dimensional Space*
(`arXiv:2212.00049v1`).

## Main declarations

- `classicalBasisZero`, `classicalBasisCos`, `classicalBasisSin`: classical trigonometric Fourier
  basis functions $\varphi_0(t) = 1$, $\varphi_{1,n}(t) = \cos(n\omega t)$, and
  $\varphi_{2,n}(t) = \sin(n\omega t)$.
- `periodicWeylMultiplier`, `periodicWeylDeriv`, `periodicCosMode`, `periodicSinMode`: periodic
  Weyl fractional derivative operator $D^\alpha$ on $T$-periodic functions
  $f : \mathrm{AddCircle}\ T \to \mathbb{C}$ defined spectrally via Mathlib's `fourierCoeff` and
  `fourier`, together with exact evaluations on constants, characters $e^{in\omega t}$, and real
  cosine/sine modes.
- `weylFracDerivExp`, `weylFracDerivCos`, `weylFracDerivSin`,
  `tendsto_weylComplexDifferintegral_cexp_i_mul`: positive-frequency ($\lambda > 0$) Weyl
  oscillatory evaluations and their Abel-regularized ($\varepsilon \to 0^+$) derivation from the
  whole-line Weyl differintegral `MeasureTheory.weylComplexDifferintegral`.
- `fracBasisZero`, `fracBasisCos`, `fracBasisSin`,
  `fracBasisCos_eq_normalized_periodicWeylDeriv`, `fracBasisSin_eq_normalized_periodicWeylDeriv`,
  `fracBasisCos_eq_normalized_weylFracDeriv`, `fracBasisSin_eq_normalized_weylFracDeriv`:
  normalized fractional-order basis functions $\varphi_0^\alpha(t) = \cos(\pi\alpha/2)$,
  $\varphi_{1,n}^\alpha(t) = \cos(n\omega t + \pi\alpha/2)$, and
  $\varphi_{2,n}^\alpha(t) = \sin(n\omega t + \pi\alpha/2)$ (Definition 2, Eqs. (3)–(4)).
- `tendsto_classicalBasisCos_zero`, `tendsto_normalized_weylFracDerivCos_zero`: Lemma 1 showing
  $\lim_{\lambda \to 0^+} \lambda^{-\alpha} D^\alpha\{\cos(\lambda t)\} = \cos(\pi\alpha/2)$.
- `integral_fracBasisCos_mul_fracBasisCos`, `integral_fracBasisSin_mul_fracBasisSin`,
  `integral_fracBasisCos_mul_fracBasisSin`, `integral_fracBasisCos_mul_cos`,
  `integral_fracBasisSin_mul_cos`, `integral_fracBasisCos_mul_sin`,
  `integral_fracBasisSin_mul_sin`: $L^2([-T/2, T/2], \frac{2}{T}\,dt)$ orthonormality and
  mixed inner products used in Theorem 1.

## Source correspondence

- `FFD.tex`, Section 2, Eqs. (1)–(7), Definition 2, Lemma 1, and Theorem 1 proof orthogonality
  identities (lines 127–171, 239–259).
-/

@[expose] public section

namespace Papers.arxiv_2212_00049

open scoped Real
open Filter MeasureTheory intervalIntegral

/-! ### Classical Trigonometric Fourier Basis Functions -/

/-- The constant classical Fourier basis function $\varphi_0(t) = 1$. -/
def classicalBasisZero (_t : ℝ) : ℝ := 1

/-- The $n$-th classical cosine Fourier basis function $\varphi_{1,n}(t) = \cos(n\omega t)$. -/
noncomputable def classicalBasisCos (n : ℕ) (ω t : ℝ) : ℝ := Real.cos (n * ω * t)

/-- The $n$-th classical sine Fourier basis function $\varphi_{2,n}(t) = \sin(n\omega t)$. -/
noncomputable def classicalBasisSin (n : ℕ) (ω t : ℝ) : ℝ := Real.sin (n * ω * t)

@[simp]
theorem classicalBasisZero_apply (t : ℝ) : classicalBasisZero t = 1 := rfl

@[simp]
theorem classicalBasisCos_apply (n : ℕ) (ω t : ℝ) :
    classicalBasisCos n ω t = Real.cos (n * ω * t) := rfl

@[simp]
theorem classicalBasisSin_apply (n : ℕ) (ω t : ℝ) :
    classicalBasisSin n ω t = Real.sin (n * ω * t) := rfl

/-! ### Periodic Weyl Fractional Derivative Operator on `AddCircle T` -/

/-- Fourier multiplier $m_\alpha(T, n)$ of the periodic Weyl fractional derivative $D^\alpha$ on
$\mathrm{AddCircle}\ T$ (fundamental angular frequency $\omega = 2\pi / T$):
$m_\alpha(T, 0) = 1$ if $\alpha = 0$ and $0$ if $\alpha \neq 0$, while for $n \neq 0$,
$m_\alpha(T, n) = (i n \omega)^\alpha$ using the principal complex power. -/
noncomputable def periodicWeylMultiplier (α T : ℝ) (n : ℤ) : ℂ :=
  if n = 0 then
    if α = 0 then 1 else 0
  else
    (Complex.I * ((n : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ)))) ^ (α : ℂ)

/-- Periodic Weyl fractional derivative $(D^\alpha f)(x)$ of order $\alpha \in \mathbb{R}$ for a
$T$-periodic function $f : \mathrm{AddCircle}\ T \to \mathbb{C}$, defined spectrally via
Mathlib's `fourierCoeff` and `fourier`:
$(D^\alpha f)(x) = \sum_{n \in \mathbb{Z}} m_\alpha(T, n) \widehat{f}(n) e^{2\pi i n x / T}$. -/
noncomputable def periodicWeylDeriv (α : ℝ) {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  ∑' n : ℤ, (periodicWeylMultiplier α T n * fourierCoeff f n) * fourier n x

theorem periodicWeylMultiplier_def (α T : ℝ) (n : ℤ) :
    periodicWeylMultiplier α T n =
      if n = 0 then
        if α = 0 then 1 else 0
      else
        (Complex.I * ((n : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ)))) ^ (α : ℂ) := rfl

theorem periodicWeylDeriv_def (α : ℝ) {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℂ) (x : AddCircle T) :
    periodicWeylDeriv α f x =
      ∑' n : ℤ, (periodicWeylMultiplier α T n * fourierCoeff f n) * fourier n x := rfl

/-- The $k$-th $T$-periodic cosine mode on $\mathrm{AddCircle}\ T$,
$x \mapsto \frac{1}{2}(e^{2\pi i k x / T} + e^{-2\pi i k x / T})$, which restricts at
$x = (t : \mathrm{AddCircle}\ T)$ to $\cos(k \frac{2\pi}{T} t)$. -/
noncomputable def periodicCosMode (T : ℝ) (k : ℕ) (x : AddCircle T) : ℂ :=
  (fourier (k : ℤ) x + fourier (-(k : ℤ)) x) / 2

/-- The $k$-th $T$-periodic sine mode on $\mathrm{AddCircle}\ T$,
$x \mapsto \frac{1}{2i}(e^{2\pi i k x / T} - e^{-2\pi i k x / T})$, which restricts at
$x = (t : \mathrm{AddCircle}\ T)$ to $\sin(k \frac{2\pi}{T} t)$. -/
noncomputable def periodicSinMode (T : ℝ) (k : ℕ) (x : AddCircle T) : ℂ :=
  (fourier (k : ℤ) x - fourier (-(k : ℤ)) x) / (2 * Complex.I)

theorem periodicWeylMultiplier_zero_order (T : ℝ) (n : ℤ) :
    periodicWeylMultiplier 0 T n = 1 := by
  by_cases hn : n = 0
  · simp [periodicWeylMultiplier, hn]
  · simp [periodicWeylMultiplier, hn]

/-- Order-$0$ identity: for any $f : \mathrm{AddCircle}\ T \to \mathbb{C}$ with summable Fourier
coefficients, $D^0 f = f$. -/
theorem periodicWeylDeriv_zero_order {T : ℝ} [hT : Fact (0 < T)]
    {f : AddCircle T → ℂ} (hf_cont : Continuous f) (hf : Summable (fourierCoeff f))
    (x : AddCircle T) :
    periodicWeylDeriv 0 f x = f x := by
  have hterm : (fun n : ℤ ↦ (periodicWeylMultiplier 0 T n * fourierCoeff f n) * fourier n x) =
      (fun n : ℤ ↦ fourierCoeff (⟨f, hf_cont⟩ : C(AddCircle T, ℂ)) n • fourier n x) := by
    ext n
    rw [periodicWeylMultiplier_zero_order, one_mul, smul_eq_mul]
    rfl
  rw [periodicWeylDeriv, hterm]
  exact (has_pointwise_sum_fourier_series_of_summable (f := ⟨f, hf_cont⟩) hf x).tsum_eq

/-- Action of the periodic Weyl fractional derivative on constant functions: $D^0\{c\} = c$ and
$D^\alpha\{c\} = 0$ for every $\alpha \neq 0$. -/
theorem periodicWeylDeriv_const (α : ℝ) {T : ℝ} [hT : Fact (0 < T)] (c : ℂ)
    (x : AddCircle T) :
    periodicWeylDeriv α (fun _ : AddCircle T ↦ c) x = if α = 0 then c else 0 := by
  rw [periodicWeylDeriv, fourierCoeff_const]
  have hterm : (fun n : ℤ ↦
      (periodicWeylMultiplier α T n * (Pi.single 0 c : ℤ → ℂ) n) * fourier n x) =
      (fun n : ℤ ↦ if n = 0 then (if α = 0 then c else 0) else 0) := by
    ext n
    by_cases hn : n = 0
    · subst hn
      simp [periodicWeylMultiplier]
    · simp [hn]
  rw [hterm, tsum_ite_eq]

theorem periodicWeylDeriv_const_one_zero {T : ℝ} [hT : Fact (0 < T)] (x : AddCircle T) :
    periodicWeylDeriv 0 (fun _ : AddCircle T ↦ (1 : ℂ)) x = 1 := by
  simp [periodicWeylDeriv_const]

theorem periodicWeylDeriv_const_one_of_ne_zero {α : ℝ} (hα : α ≠ 0) {T : ℝ} [hT : Fact (0 < T)]
    (x : AddCircle T) :
    periodicWeylDeriv α (fun _ : AddCircle T ↦ (1 : ℂ)) x = 0 := by
  simp [periodicWeylDeriv_const, hα]

/-- Eigenfunction property on characters of $\mathrm{AddCircle}\ T$:
$D^\alpha(e_n) = m_\alpha(T, n) e_n$ for every $n \in \mathbb{Z}$. -/
theorem periodicWeylDeriv_fourier (α : ℝ) {T : ℝ} [hT : Fact (0 < T)] (n : ℤ)
    (x : AddCircle T) :
    periodicWeylDeriv α (fourier n) x = periodicWeylMultiplier α T n * fourier n x := by
  rw [periodicWeylDeriv, fourierCoeff_fourier]
  have hterm : (fun m : ℤ ↦
      (periodicWeylMultiplier α T m * (Pi.single n (1 : ℂ) : ℤ → ℂ) m) * fourier m x) =
      (fun m : ℤ ↦ if m = n then periodicWeylMultiplier α T n * fourier n x else 0) := by
    ext m
    by_cases hm : m = n
    · subst hm
      simp
    · simp [hm]
  rw [hterm, tsum_ite_eq]

/-! ### Weyl Fractional Derivative on Oscillatory Modes ($\lambda > 0$) -/

/-- The Weyl fractional derivative of order $\alpha$ applied to $t \mapsto e^{i\lambda t}$ for
$\lambda > 0$, given by
$D^\alpha\{e^{i\lambda t}\} = \lambda^\alpha e^{i(\lambda t + \pi\alpha/2)}$. -/
noncomputable def weylFracDerivExp (α lam t : ℝ) : ℂ :=
  (lam : ℂ) ^ (α : ℂ) * Complex.exp (Complex.I * (lam * t + Real.pi * α / 2))

/-- The Weyl fractional derivative of order $\alpha$ applied to $t \mapsto \cos(\lambda t)$ for
$\lambda > 0$, given by
$D^\alpha\{\cos(\lambda t)\} = \lambda^\alpha \cos(\lambda t + \pi\alpha/2)$. -/
noncomputable def weylFracDerivCos (α lam t : ℝ) : ℝ :=
  lam ^ α * Real.cos (lam * t + Real.pi * α / 2)

/-- The Weyl fractional derivative of order $\alpha$ applied to $t \mapsto \sin(\lambda t)$ for
$\lambda > 0$, given by
$D^\alpha\{\sin(\lambda t)\} = \lambda^\alpha \sin(\lambda t + \pi\alpha/2)$. -/
noncomputable def weylFracDerivSin (α lam t : ℝ) : ℝ :=
  lam ^ α * Real.sin (lam * t + Real.pi * α / 2)

theorem weylFracDerivExp_def (α lam t : ℝ) :
    weylFracDerivExp α lam t =
      (lam : ℂ) ^ (α : ℂ) * Complex.exp (Complex.I * (lam * t + Real.pi * α / 2)) := rfl

theorem weylFracDerivCos_def (α lam t : ℝ) :
    weylFracDerivCos α lam t = lam ^ α * Real.cos (lam * t + Real.pi * α / 2) := rfl

theorem weylFracDerivSin_def (α lam t : ℝ) :
    weylFracDerivSin α lam t = lam ^ α * Real.sin (lam * t + Real.pi * α / 2) := rfl

/-- For $\lambda > 0$,
$(i\lambda)^\alpha e^{i\lambda t} = \lambda^\alpha e^{i(\lambda t + \pi\alpha/2)}$,
matching the principal-branch fractional derivative of the complex exponential. -/
theorem weylFracDerivExp_eq_i_cpow (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (Complex.I * (lam : ℂ)) ^ (α : ℂ) * Complex.exp (Complex.I * (lam * t)) =
      weylFracDerivExp α lam t := by
  have hne : Complex.I * (lam : ℂ) ≠ 0 := by
    simp [hlam.ne']
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  rw [weylFracDerivExp_def, Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hlam_ne]
  have harg_mem : Complex.I.arg + (lam : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I, Complex.arg_ofReal_of_nonneg hlam.le, add_zero]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlog : Complex.log (Complex.I * (lam : ℂ)) =
      Complex.log (lam : ℂ) + (Real.pi / 2 : ℝ) * Complex.I := by
    rw [Complex.log_mul Complex.I_ne_zero hlam_ne harg_mem, Complex.log_I]
    push_cast
    ring
  rw [hlog, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For $\lambda > 0$, $(-i\lambda)^\alpha e^{-i\lambda t} =
\lambda^\alpha e^{i(-\lambda t - \pi\alpha/2)}$ (negative-frequency Weyl phase $-\pi\alpha/2$). -/
theorem weylFracDerivExp_neg_eq_neg_i_cpow (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (-Complex.I * (lam : ℂ)) ^ (α : ℂ) * Complex.exp (-Complex.I * (lam * t)) =
      ((lam ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-(lam : ℂ) * (t : ℂ) - (Real.pi : ℂ) * (α : ℂ) / 2)) := by
  have hne : -Complex.I * (lam : ℂ) ≠ 0 := by
    simp [hlam.ne']
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  rw [Complex.ofReal_cpow hlam.le, Complex.cpow_def_of_ne_zero hne,
    Complex.cpow_def_of_ne_zero hlam_ne]
  have harg_mem : (-Complex.I).arg + (lam : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hlam.le, add_zero]
    exact Complex.arg_mem_Ioc _
  have hlog : Complex.log (-Complex.I * (lam : ℂ)) =
      Complex.log (lam : ℂ) - ((Real.pi : ℂ) / 2) * Complex.I := by
    rw [Complex.log_mul (neg_ne_zero.mpr Complex.I_ne_zero) hlam_ne harg_mem, Complex.log_neg_I]
    ring
  rw [hlog, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- Abel-regularized ($\varepsilon \to 0^+$) whole-line Weyl fractional differintegral derivation:
applying `MeasureTheory.weylComplexDifferintegral` to the damped oscillatory mode
$y \mapsto e^{(\varepsilon + i\lambda)y}$ ($\varepsilon > 0$, $\lambda > 0$) and taking
$\varepsilon \to 0^+$ yields
$D^\alpha\{e^{i\lambda t}\} = \lambda^\alpha e^{i(\lambda t + \pi\alpha/2)}$. -/
theorem tendsto_weylComplexDifferintegral_cexp_i_mul (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) :
    Tendsto (fun ε : ℝ ↦
        weylComplexDifferintegral (α : ℂ)
          (fun y : ℝ ↦ Complex.exp (((ε : ℂ) + Complex.I * (lam : ℂ)) * (y : ℂ))) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (weylFracDerivExp α lam t)) := by
  have hslit : Complex.I * (lam : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp [hlam.ne']
  have hc_tend : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + Complex.I * (lam : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I * (lam : ℂ))) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + Complex.I * (lam : ℂ))
        (nhds 0) (nhds ((0 : ℂ) + Complex.I * (lam : ℂ))) :=
      (Complex.continuous_ofReal.tendsto 0).add tendsto_const_nhds
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hpow_tend : Tendsto (fun ε : ℝ ↦ ((ε : ℂ) + Complex.I * (lam : ℂ)) ^ (α : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Complex.I * (lam : ℂ)) ^ (α : ℂ))) :=
    (_root_.continuousAt_cpow_const hslit).tendsto.comp hc_tend
  have hexp_tend : Tendsto
      (fun ε : ℝ ↦ Complex.exp (((ε : ℂ) + Complex.I * (lam : ℂ)) * (t : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (Complex.I * ((lam : ℂ) * (t : ℂ))))) := by
    rw [← mul_assoc]
    exact (Complex.continuous_exp.tendsto _).comp (hc_tend.mul tendsto_const_nhds)
  have hprod := hpow_tend.mul hexp_tend
  rw [← weylFracDerivExp_eq_i_cpow α hlam t]
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hre : 0 < ((ε : ℂ) + Complex.I * (lam : ℂ)).re := by simp [hε]
  exact (weylComplexDifferintegral_cexp_mul (α : ℂ) hre t).symm

/-- The real part of $D^\alpha\{e^{i\lambda t}\}$ for $\lambda > 0$ equals
$D^\alpha\{\cos(\lambda t)\}$. -/
theorem re_weylFracDerivExp (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (weylFracDerivExp α lam t).re = weylFracDerivCos α lam t := by
  rw [weylFracDerivExp_def, weylFracDerivCos_def, ← Complex.ofReal_cpow hlam.le]
  have hexp : Complex.exp (Complex.I * ↑(lam * t + Real.pi * α / 2)) =
      Complex.cos ↑(lam * t + Real.pi * α / 2) +
        Complex.sin ↑(lam * t + Real.pi * α / 2) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have hcast : Complex.I * ((lam : ℂ) * (t : ℂ) + (Real.pi : ℂ) * (α : ℂ) / 2) =
      Complex.I * ↑(lam * t + Real.pi * α / 2) := by
    push_cast
    ring
  rw [hcast, hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re,
    Complex.sin_ofReal_im, Complex.I_im]
  ring

/-- The imaginary part of $D^\alpha\{e^{i\lambda t}\}$ for $\lambda > 0$ equals
$D^\alpha\{\sin(\lambda t)\}$. -/
theorem im_weylFracDerivExp (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (weylFracDerivExp α lam t).im = weylFracDerivSin α lam t := by
  rw [weylFracDerivExp_def, weylFracDerivSin_def, ← Complex.ofReal_cpow hlam.le]
  have hexp : Complex.exp (Complex.I * ↑(lam * t + Real.pi * α / 2)) =
      Complex.cos ↑(lam * t + Real.pi * α / 2) +
        Complex.sin ↑(lam * t + Real.pi * α / 2) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have hcast : Complex.I * ((lam : ℂ) * (t : ℂ) + (Real.pi : ℂ) * (α : ℂ) / 2) =
      Complex.I * ↑(lam * t + Real.pi * α / 2) := by
    push_cast
    ring
  rw [hcast, hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im,
    Complex.sin_ofReal_im, Complex.I_re]
  ring

@[simp]
theorem weylFracDerivCos_zero (lam t : ℝ) :
    weylFracDerivCos 0 lam t = Real.cos (lam * t) := by
  simp [weylFracDerivCos]

@[simp]
theorem weylFracDerivSin_zero (lam t : ℝ) :
    weylFracDerivSin 0 lam t = Real.sin (lam * t) := by
  simp [weylFracDerivSin]

/-- At $\alpha = 1$, $D^1\{\cos(\lambda t)\}$ agrees with the ordinary first derivative
$\frac{d}{dt}\cos(\lambda t) = -\lambda\sin(\lambda t)$. -/
theorem weylFracDerivCos_one (lam t : ℝ) :
    weylFracDerivCos 1 lam t = deriv (fun s ↦ Real.cos (lam * s)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (lam * s)) (-Real.sin (lam * t) * lam) t :=
    HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos (lam * t)) hlin
  rw [hd.deriv, weylFracDerivCos_def, Real.rpow_one, mul_one, Real.cos_add_pi_div_two]
  ring

/-- At $\alpha = 1$, $D^1\{\sin(\lambda t)\}$ agrees with the ordinary first derivative
$\frac{d}{dt}\sin(\lambda t) = \lambda\cos(\lambda t)$. -/
theorem weylFracDerivSin_one (lam t : ℝ) :
    weylFracDerivSin 1 lam t = deriv (fun s ↦ Real.sin (lam * s)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (lam * s)) (Real.cos (lam * t) * lam) t :=
    HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin (lam * t)) hlin
  rw [hd.deriv, weylFracDerivSin_def, Real.rpow_one, mul_one, Real.sin_add_pi_div_two]
  ring

/-- Restriction of `periodicCosMode T k` to $x = (t : \mathrm{AddCircle}\ T)$ equals
$\cos(k \frac{2\pi}{T} t)$. -/
theorem periodicCosMode_coe (T : ℝ) (k : ℕ) (t : ℝ) :
    periodicCosMode T k (t : AddCircle T) =
      (classicalBasisCos k (2 * Real.pi / T) t : ℂ) := by
  rw [periodicCosMode, fourier_coe_apply, fourier_coe_apply, classicalBasisCos_apply]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (t : ℂ) / (T : ℂ) =
      ↑((k : ℝ) * (2 * Real.pi / T) * t) * Complex.I := by
    push_cast
    ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (t : ℂ) / (T : ℂ) =
      -(↑((k : ℝ) * (2 * Real.pi / T) * t) * Complex.I) := by
    simp only [Int.cast_neg, Int.cast_natCast]
    push_cast
    ring
  rw [h1, h2, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

/-- Restriction of `periodicSinMode T k` to $x = (t : \mathrm{AddCircle}\ T)$ equals
$\sin(k \frac{2\pi}{T} t)$. -/
theorem periodicSinMode_coe (T : ℝ) (k : ℕ) (t : ℝ) :
    periodicSinMode T k (t : AddCircle T) =
      (classicalBasisSin k (2 * Real.pi / T) t : ℂ) := by
  rw [periodicSinMode, fourier_coe_apply, fourier_coe_apply, classicalBasisSin_apply]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (t : ℂ) / (T : ℂ) =
      ↑((k : ℝ) * (2 * Real.pi / T) * t) * Complex.I := by
    push_cast
    ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (t : ℂ) / (T : ℂ) =
      -(↑((k : ℝ) * (2 * Real.pi / T) * t) * Complex.I) := by
    simp only [Int.cast_neg, Int.cast_natCast]
    push_cast
    ring
  rw [h1, h2, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_sin]
  have hnum :
      (Complex.cos ↑((k : ℝ) * (2 * Real.pi / T) * t) +
          Complex.sin ↑((k : ℝ) * (2 * Real.pi / T) * t) * Complex.I) -
        (Complex.cos ↑((k : ℝ) * (2 * Real.pi / T) * t) +
          -Complex.sin ↑((k : ℝ) * (2 * Real.pi / T) * t) * Complex.I) =
      Complex.sin ↑((k : ℝ) * (2 * Real.pi / T) * t) * (2 * Complex.I) := by
    ring
  rw [hnum, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

/-- Periodic Weyl fractional derivative of the positive harmonic $e_k$ ($k \ge 1$) on
$\mathrm{AddCircle}\ T$ (with $\omega = 2\pi / T$). -/
theorem periodicWeylDeriv_fourier_pos (α : ℝ) {T : ℝ} [hT : Fact (0 < T)] {k : ℕ}
    (hk : 1 ≤ k) (t : ℝ) :
    periodicWeylDeriv α (fourier (k : ℤ)) (t : AddCircle T) =
      weylFracDerivExp α ((k : ℝ) * (2 * Real.pi / T)) t := by
  have hk0 : (k : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hpos : 0 < (k : ℝ) * (2 * Real.pi / T) :=
    mul_pos hk' (div_pos (mul_pos two_pos Real.pi_pos) hT.out)
  rw [periodicWeylDeriv_fourier, periodicWeylMultiplier, ite_eq_right hk0, fourier_coe_apply,
    ← weylFracDerivExp_eq_i_cpow α hpos t]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- Periodic Weyl fractional derivative of the negative harmonic $e_{-k}$ ($k \ge 1$) on
$\mathrm{AddCircle}\ T$: carries phase $-\pi\alpha/2$ rather than $+\pi\alpha/2$. -/
theorem periodicWeylDeriv_fourier_neg (α : ℝ) {T : ℝ} [hT : Fact (0 < T)] {k : ℕ}
    (hk : 1 ≤ k) (t : ℝ) :
    periodicWeylDeriv α (fourier (-(k : ℤ))) (t : AddCircle T) =
      ((((k : ℝ) * (2 * Real.pi / T)) ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((-(k : ℤ) : ℂ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ) -
            (Real.pi : ℂ) * (α : ℂ) / 2)) := by
  have hk0 : -(k : ℤ) ≠ 0 :=
    neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)))
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hpos : 0 < (k : ℝ) * (2 * Real.pi / T) :=
    mul_pos hk' (div_pos (mul_pos two_pos Real.pi_pos) hT.out)
  rw [periodicWeylDeriv_fourier, periodicWeylMultiplier, ite_eq_right hk0, fourier_coe_apply]
  have hbase : Complex.I * (((-(k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ))) =
      -Complex.I * (((k : ℝ) * (2 * Real.pi / T) : ℝ) : ℂ) := by
    simp only [Int.cast_neg, Int.cast_natCast]
    push_cast
    ring
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (t : ℂ) / (T : ℂ) =
      -Complex.I * (((k : ℝ) * (2 * Real.pi / T) : ℝ) * (t : ℂ)) := by
    simp only [Int.cast_neg, Int.cast_natCast]
    push_cast
    ring
  rw [hbase, hexp, weylFracDerivExp_neg_eq_neg_i_cpow α hpos t]
  congr 2
  push_cast
  ring

private lemma fourierCoeff_periodicCosMode {T : ℝ} [hT : Fact (0 < T)] (k : ℕ) (n : ℤ) :
    fourierCoeff (periodicCosMode T k) n =
      ((Pi.single (k : ℤ) (1 : ℂ) : ℤ → ℂ) n +
        (Pi.single (-(k : ℤ)) (1 : ℂ) : ℤ → ℂ) n) / 2 := by
  have hf1 : Integrable (fun x : AddCircle T ↦
      @fourier T (-n) x • (fourier (k : ℤ) x)) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (X := AddCircle T) (by fun_prop)
      (.of_compactSpace _)
  have hf2 : Integrable (fun x : AddCircle T ↦
      @fourier T (-n) x • (fourier (-(k : ℤ)) x)) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (X := AddCircle T) (by fun_prop)
      (.of_compactSpace _)
  have h1 : fourierCoeff (fourier (T := T) (k : ℤ)) n =
      (Pi.single (k : ℤ) (1 : ℂ) : ℤ → ℂ) n := by
    rw [fourierCoeff_fourier]
  have h2 : fourierCoeff (fourier (T := T) (-(k : ℤ))) n =
      (Pi.single (-(k : ℤ)) (1 : ℂ) : ℤ → ℂ) n := by
    rw [fourierCoeff_fourier]
  rw [← h1, ← h2, fourierCoeff, fourierCoeff, fourierCoeff]
  have hfun : (fun x : AddCircle T ↦ @fourier T (-n) x • periodicCosMode T k x) =
      (fun x : AddCircle T ↦ (2 : ℂ)⁻¹ •
        (@fourier T (-n) x • fourier (k : ℤ) x + @fourier T (-n) x • fourier (-(k : ℤ)) x)) := by
    ext x
    simp only [periodicCosMode, smul_eq_mul]
    ring
  rw [hfun, MeasureTheory.integral_smul, integral_add hf1 hf2, smul_eq_mul]
  ring

private lemma fourierCoeff_periodicSinMode {T : ℝ} [hT : Fact (0 < T)] (k : ℕ) (n : ℤ) :
    fourierCoeff (periodicSinMode T k) n =
      ((Pi.single (k : ℤ) (1 : ℂ) : ℤ → ℂ) n -
        (Pi.single (-(k : ℤ)) (1 : ℂ) : ℤ → ℂ) n) / (2 * Complex.I) := by
  have hf1 : Integrable (fun x : AddCircle T ↦
      @fourier T (-n) x • (fourier (k : ℤ) x)) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (X := AddCircle T) (by fun_prop)
      (.of_compactSpace _)
  have hf2 : Integrable (fun x : AddCircle T ↦
      @fourier T (-n) x • (fourier (-(k : ℤ)) x)) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (X := AddCircle T) (by fun_prop)
      (.of_compactSpace _)
  have h1 : fourierCoeff (fourier (T := T) (k : ℤ)) n =
      (Pi.single (k : ℤ) (1 : ℂ) : ℤ → ℂ) n := by
    rw [fourierCoeff_fourier]
  have h2 : fourierCoeff (fourier (T := T) (-(k : ℤ))) n =
      (Pi.single (-(k : ℤ)) (1 : ℂ) : ℤ → ℂ) n := by
    rw [fourierCoeff_fourier]
  rw [← h1, ← h2, fourierCoeff, fourierCoeff, fourierCoeff]
  have hfun : (fun x : AddCircle T ↦ @fourier T (-n) x • periodicSinMode T k x) =
      (fun x : AddCircle T ↦ (2 * Complex.I)⁻¹ •
        (@fourier T (-n) x • fourier (k : ℤ) x - @fourier T (-n) x • fourier (-(k : ℤ)) x)) := by
    ext x
    simp only [periodicSinMode, smul_eq_mul]
    ring
  rw [hfun, MeasureTheory.integral_smul, integral_sub hf1 hf2, smul_eq_mul]
  ring

/-- Periodic Weyl fractional derivative of the $k$-th cosine mode ($k \ge 1$) on
$\mathrm{AddCircle}\ T$:
$D^\alpha\{\cos(k\omega t)\} = (k\omega)^\alpha \cos(k\omega t + \pi\alpha/2)$. -/
theorem periodicWeylDeriv_periodicCosMode (α : ℝ) {T : ℝ} [hT : Fact (0 < T)] {k : ℕ}
    (hk : 1 ≤ k) (t : ℝ) :
    periodicWeylDeriv α (periodicCosMode T k) (t : AddCircle T) =
      (weylFracDerivCos α ((k : ℝ) * (2 * Real.pi / T)) t : ℂ) := by
  have hkpos : (0 : ℤ) < (k : ℤ) :=
    Int.natCast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hkne : (k : ℤ) ≠ -(k : ℤ) := by omega
  rw [periodicWeylDeriv]
  have hterm : (fun n : ℤ ↦
      (periodicWeylMultiplier α T n * fourierCoeff (periodicCosMode T k) n) *
        fourier n (t : AddCircle T)) =
      (fun n : ℤ ↦
        (if n = (k : ℤ) then
          periodicWeylMultiplier α T (k : ℤ) * fourier (k : ℤ) (t : AddCircle T) / 2 else 0) +
        (if n = -(k : ℤ) then
          periodicWeylMultiplier α T (-(k : ℤ)) *
            fourier (-(k : ℤ)) (t : AddCircle T) / 2 else 0)) := by
    ext n
    rw [fourierCoeff_periodicCosMode]
    by_cases h1 : n = (k : ℤ)
    · subst h1
      simp [hkne]
      ring
    · by_cases h2 : n = -(k : ℤ)
      · subst h2
        simp [hkne.symm]
        ring
      · simp [h1, h2]
  have hs1 : Summable (fun n : ℤ ↦
      if n = (k : ℤ) then
        periodicWeylMultiplier α T (k : ℤ) * fourier (k : ℤ) (t : AddCircle T) / 2 else 0) :=
    summable_of_ne_finset_zero (s := {(k : ℤ)}) fun n hn ↦ by
      simp at hn; simp [hn]
  have hs2 : Summable (fun n : ℤ ↦
      if n = -(k : ℤ) then
        periodicWeylMultiplier α T (-(k : ℤ)) * fourier (-(k : ℤ)) (t : AddCircle T) / 2 else 0) :=
    summable_of_ne_finset_zero (s := {-(k : ℤ)}) fun n hn ↦ by
      simp at hn; simp [hn]
  rw [hterm, hs1.tsum_add hs2, tsum_ite_eq, tsum_ite_eq,
    ← periodicWeylDeriv_fourier α (k : ℤ), ← periodicWeylDeriv_fourier α (-(k : ℤ)),
    periodicWeylDeriv_fourier_pos α hk t, periodicWeylDeriv_fourier_neg α hk t,
    weylFracDerivExp_def, weylFracDerivCos_def]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hpos : 0 < (k : ℝ) * (2 * Real.pi / T) :=
    mul_pos hk' (div_pos (mul_pos two_pos Real.pi_pos) hT.out)
  rw [← Complex.ofReal_cpow hpos.le, Complex.ofReal_mul]
  have harg1 : Complex.I * (((k : ℝ) : ℂ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ) +
      (Real.pi : ℂ) * (α : ℂ) / 2) =
      ↑((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) * Complex.I := by
    push_cast; ring
  have harg2 : Complex.I * ((-(k : ℤ) : ℂ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ) -
      (Real.pi : ℂ) * (α : ℂ) / 2) =
      -(↑((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) * Complex.I) := by
    simp only [Int.cast_natCast]; push_cast; ring
  rw [harg1, harg2, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos]
  calc ((((k : ℝ) * (2 * Real.pi / T)) ^ α : ℝ) : ℂ) *
          ((Real.cos ((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) : ℂ) +
            Complex.sin ↑((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) * Complex.I) /
        2 +
      ((((k : ℝ) * (2 * Real.pi / T)) ^ α : ℝ) : ℂ) *
          ((Real.cos ((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) : ℂ) +
            -Complex.sin ↑((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) * Complex.I) /
        2
      = ((((k : ℝ) * (2 * Real.pi / T)) ^ α : ℝ) : ℂ) *
          (Real.cos ((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) : ℂ) := by ring
    _ = (((((k : ℝ) * (2 * Real.pi / T)) ^ α *
          Real.cos ((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) : ℝ)) : ℂ) := by
        rw [← Complex.ofReal_mul]

/-- Periodic Weyl fractional derivative of the $k$-th sine mode ($k \ge 1$) on
$\mathrm{AddCircle}\ T$:
$D^\alpha\{\sin(k\omega t)\} = (k\omega)^\alpha \sin(k\omega t + \pi\alpha/2)$. -/
theorem periodicWeylDeriv_periodicSinMode (α : ℝ) {T : ℝ} [hT : Fact (0 < T)] {k : ℕ}
    (hk : 1 ≤ k) (t : ℝ) :
    periodicWeylDeriv α (periodicSinMode T k) (t : AddCircle T) =
      (weylFracDerivSin α ((k : ℝ) * (2 * Real.pi / T)) t : ℂ) := by
  have hkpos : (0 : ℤ) < (k : ℤ) :=
    Int.natCast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hkne : (k : ℤ) ≠ -(k : ℤ) := by omega
  rw [periodicWeylDeriv]
  have hterm : (fun n : ℤ ↦
      (periodicWeylMultiplier α T n * fourierCoeff (periodicSinMode T k) n) *
        fourier n (t : AddCircle T)) =
      (fun n : ℤ ↦
        (if n = (k : ℤ) then
          periodicWeylMultiplier α T (k : ℤ) * fourier (k : ℤ) (t : AddCircle T) /
            (2 * Complex.I) else 0) +
        (if n = -(k : ℤ) then
          -(periodicWeylMultiplier α T (-(k : ℤ)) * fourier (-(k : ℤ)) (t : AddCircle T) /
            (2 * Complex.I)) else 0)) := by
    ext n
    rw [fourierCoeff_periodicSinMode]
    by_cases h1 : n = (k : ℤ)
    · subst h1
      simp only [Pi.single_apply, hkne, ↓reduceIte, add_zero, sub_zero]
      rw [div_eq_mul_inv, mul_inv, Complex.inv_I, div_eq_mul_inv, mul_inv, Complex.inv_I]
      ring
    · by_cases h2 : n = -(k : ℤ)
      · subst h2
        simp only [Pi.single_apply, hkne.symm, ↓reduceIte, zero_add, zero_sub]
        rw [div_eq_mul_inv, mul_inv, Complex.inv_I, div_eq_mul_inv, mul_inv, Complex.inv_I]
        ring
      · simp [h1, h2]
  have hs1 : Summable (fun n : ℤ ↦
      if n = (k : ℤ) then
        periodicWeylMultiplier α T (k : ℤ) * fourier (k : ℤ) (t : AddCircle T) /
          (2 * Complex.I) else 0) :=
    summable_of_ne_finset_zero (s := {(k : ℤ)}) fun n hn ↦ by
      simp at hn; simp [hn]
  have hs2 : Summable (fun n : ℤ ↦
      if n = -(k : ℤ) then
        -(periodicWeylMultiplier α T (-(k : ℤ)) * fourier (-(k : ℤ)) (t : AddCircle T) /
          (2 * Complex.I)) else 0) :=
    summable_of_ne_finset_zero (s := {-(k : ℤ)}) fun n hn ↦ by
      simp at hn; simp [hn]
  rw [hterm, hs1.tsum_add hs2, tsum_ite_eq, tsum_ite_eq,
    ← periodicWeylDeriv_fourier α (k : ℤ), ← periodicWeylDeriv_fourier α (-(k : ℤ)),
    periodicWeylDeriv_fourier_pos α hk t, periodicWeylDeriv_fourier_neg α hk t,
    weylFracDerivExp_def, weylFracDerivSin_def]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hpos : 0 < (k : ℝ) * (2 * Real.pi / T) :=
    mul_pos hk' (div_pos (mul_pos two_pos Real.pi_pos) hT.out)
  rw [← Complex.ofReal_cpow hpos.le, Complex.ofReal_mul]
  have harg1 : Complex.I * (((k : ℝ) : ℂ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ) +
      (Real.pi : ℂ) * (α : ℂ) / 2) =
      ↑((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) * Complex.I := by
    push_cast; ring
  have harg2 : Complex.I * ((-(k : ℤ) : ℂ) * ((2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ) -
      (Real.pi : ℂ) * (α : ℂ) / 2) =
      -(↑((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) * Complex.I) := by
    simp only [Int.cast_natCast]; push_cast; ring
  rw [harg1, harg2, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_sin]
  have hnum :
      ((((k : ℝ) * (2 * Real.pi / T)) ^ α : ℝ) : ℂ) *
          (Complex.cos ↑((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) +
            (Real.sin ((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) : ℂ) * Complex.I) /
          (2 * Complex.I) +
        -(((((k : ℝ) * (2 * Real.pi / T)) ^ α : ℝ) : ℂ) *
          (Complex.cos ↑((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) +
            -(Real.sin ((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) : ℂ) * Complex.I) /
          (2 * Complex.I)) =
      ((((k : ℝ) * (2 * Real.pi / T)) ^ α : ℝ) : ℂ) *
        (Real.sin ((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) : ℂ) *
        (2 * Complex.I) / (2 * Complex.I) := by
    ring
  rw [hnum, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    ← Complex.ofReal_mul]

/-! ### Fractional-Order Trigonometric Basis Functions (Definition 2 and Lemma 1) -/

/-- The zeroth fractional basis function $\varphi_0^\alpha(t) = \cos(\pi\alpha/2)$ (Lemma 1). -/
noncomputable def fracBasisZero (α : ℝ) (_t : ℝ) : ℝ :=
  Real.cos (Real.pi * α / 2)

/-- The $n$-th fractional cosine basis function
$\varphi_{1,n}^\alpha(t) = \cos(n\omega t + \pi\alpha/2)$ (Definition 2, Eq. (3)). -/
noncomputable def fracBasisCos (α : ℝ) (n : ℕ) (ω t : ℝ) : ℝ :=
  Real.cos (n * ω * t + Real.pi * α / 2)

/-- The $n$-th fractional sine basis function
$\varphi_{2,n}^\alpha(t) = \sin(n\omega t + \pi\alpha/2)$ (Definition 2, Eq. (4)). -/
noncomputable def fracBasisSin (α : ℝ) (n : ℕ) (ω t : ℝ) : ℝ :=
  Real.sin (n * ω * t + Real.pi * α / 2)

@[simp]
theorem fracBasisZero_apply (α t : ℝ) :
    fracBasisZero α t = Real.cos (Real.pi * α / 2) := rfl

@[simp]
theorem fracBasisCos_apply (α : ℝ) (n : ℕ) (ω t : ℝ) :
    fracBasisCos α n ω t = Real.cos (n * ω * t + Real.pi * α / 2) := rfl

@[simp]
theorem fracBasisSin_apply (α : ℝ) (n : ℕ) (ω t : ℝ) :
    fracBasisSin α n ω t = Real.sin (n * ω * t + Real.pi * α / 2) := rfl

theorem fracBasisZero_zero (t : ℝ) : fracBasisZero 0 t = classicalBasisZero t := by
  simp

theorem fracBasisCos_zero (n : ℕ) (ω t : ℝ) :
    fracBasisCos 0 n ω t = classicalBasisCos n ω t := by
  simp

theorem fracBasisSin_zero (n : ℕ) (ω t : ℝ) :
    fracBasisSin 0 n ω t = classicalBasisSin n ω t := by
  simp

/-- Definition 2, Eq. (3) via the periodic Weyl fractional derivative operator on
$\mathrm{AddCircle}\ T$ ($\omega = 2\pi / T$, $k \ge 1$):
$\varphi_{1,k}^\alpha(t) = (k\omega)^{-\alpha} D^\alpha\{\cos(k\omega t)\}$. -/
theorem fracBasisCos_eq_normalized_periodicWeylDeriv (α : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ((((k : ℝ) * (2 * Real.pi / T)) ^ α : ℝ) : ℂ)⁻¹ *
        periodicWeylDeriv α (periodicCosMode T k) (t : AddCircle T) =
      (fracBasisCos α k (2 * Real.pi / T) t : ℂ) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hpos : 0 < (k : ℝ) * (2 * Real.pi / T) :=
    mul_pos hk' (div_pos (mul_pos two_pos Real.pi_pos) hT.out)
  rw [periodicWeylDeriv_periodicCosMode α hk t, weylFracDerivCos_def, fracBasisCos_apply,
    Complex.ofReal_mul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos α).ne'), one_mul]

/-- Definition 2, Eq. (4) via the periodic Weyl fractional derivative operator on
$\mathrm{AddCircle}\ T$ ($\omega = 2\pi / T$, $k \ge 1$):
$\varphi_{2,k}^\alpha(t) = (k\omega)^{-\alpha} D^\alpha\{\sin(k\omega t)\}$. -/
theorem fracBasisSin_eq_normalized_periodicWeylDeriv (α : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ((((k : ℝ) * (2 * Real.pi / T)) ^ α : ℝ) : ℂ)⁻¹ *
        periodicWeylDeriv α (periodicSinMode T k) (t : AddCircle T) =
      (fracBasisSin α k (2 * Real.pi / T) t : ℂ) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hpos : 0 < (k : ℝ) * (2 * Real.pi / T) :=
    mul_pos hk' (div_pos (mul_pos two_pos Real.pi_pos) hT.out)
  rw [periodicWeylDeriv_periodicSinMode α hk t, weylFracDerivSin_def, fracBasisSin_apply,
    Complex.ofReal_mul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos α).ne'), one_mul]

/-- Definition 2, Eq. (3) in real oscillatory form for $n \ge 1$ and $\omega > 0$:
$\varphi_{1,n}^\alpha(t) = (n\omega)^{-\alpha} D^\alpha\{\cos(n\omega t)\}$. -/
theorem fracBasisCos_eq_normalized_weylFracDeriv (α : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    ((n * ω) ^ α)⁻¹ * weylFracDerivCos α (n * ω) t = fracBasisCos α n ω t := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpos : 0 < (n : ℝ) * ω := mul_pos hn' hω
  rw [weylFracDerivCos_def, fracBasisCos_apply, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos α).ne', one_mul]

/-- Definition 2, Eq. (4) in real oscillatory form for $n \ge 1$ and $\omega > 0$:
$\varphi_{2,n}^\alpha(t) = (n\omega)^{-\alpha} D^\alpha\{\sin(n\omega t)\}$. -/
theorem fracBasisSin_eq_normalized_weylFracDeriv (α : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    ((n * ω) ^ α)⁻¹ * weylFracDerivSin α (n * ω) t = fracBasisSin α n ω t := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpos : 0 < (n : ℝ) * ω := mul_pos hn' hω
  rw [weylFracDerivSin_def, fracBasisSin_apply, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos α).ne', one_mul]

/-- Lemma 1 (Eq. (6)): $\lim_{\lambda \to 0} \cos(\lambda t) = 1 = \varphi_0(t)$. -/
theorem tendsto_classicalBasisCos_zero (t : ℝ) :
    Tendsto (fun lam : ℝ ↦ Real.cos (lam * t)) (nhds 0) (nhds (classicalBasisZero t)) := by
  have hcont : Continuous (fun lam : ℝ ↦ Real.cos (lam * t)) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  simpa using hcont.tendsto 0

/-- Lemma 1 (Eq. (7)): taking the zero-frequency limit of the normalized fractional derivative
$\lambda^{-\alpha} D^\alpha\{\cos(\lambda t)\}$ as $\lambda \to 0^+$ yields
$\varphi_0^\alpha(t) = \cos(\pi\alpha/2)$. -/
theorem tendsto_normalized_weylFracDerivCos_zero (α t : ℝ) :
    Tendsto (fun lam : ℝ ↦ (lam ^ α)⁻¹ * weylFracDerivCos α lam t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fracBasisZero α t)) := by
  have hcont : Continuous (fun lam : ℝ ↦ Real.cos (lam * t + Real.pi * α / 2)) :=
    Real.continuous_cos.comp ((continuous_id.mul continuous_const).add continuous_const)
  have htend : Tendsto (fun lam : ℝ ↦ Real.cos (lam * t + Real.pi * α / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fracBasisZero α t)) := by
    simpa [fracBasisZero_apply] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [weylFracDerivCos_def, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hlam α).ne', one_mul]

/-! ### Period Integrals and Orthonormality on `[-T/2, T/2]` -/

private lemma integral_cos_linear_shift (c θ a b : ℝ) (hc : c ≠ 0) :
    ∫ t in a..b, Real.cos (c * t + θ) =
      (Real.sin (c * b + θ) - Real.sin (c * a + θ)) / c := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ Real.sin (c * s + θ) / c) (Real.cos (c * t + θ)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s + θ) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const θ
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (c * s + θ)) (Real.cos (c * t + θ) * c) t :=
      HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin (c * t + θ)) h1
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hint : IntervalIntegrable (fun t ↦ Real.cos (c * t + θ)) volume a b :=
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable a b
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma integral_sin_linear_shift (c θ a b : ℝ) (hc : c ≠ 0) :
    ∫ t in a..b, Real.sin (c * t + θ) =
      (Real.cos (c * b + θ) - Real.cos (c * a + θ)) / (-c) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ Real.cos (c * s + θ) / (-c)) (Real.sin (c * t + θ)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s + θ) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const θ
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (c * s + θ)) (-Real.sin (c * t + θ) * c) t :=
      HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos (c * t + θ)) h1
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const (-c)
  have hint : IntervalIntegrable (fun t ↦ Real.sin (c * t + θ)) volume a b :=
    (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable a b
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- For $T > 0$ and any nonzero integer $m \neq 0$ and phase $\theta \in \mathbb{R}$,
$\int_{-T/2}^{T/2} \cos(m \frac{2\pi}{T} t + \theta)\,dt = 0$. -/
theorem integral_cos_int_freq_shift_period {T : ℝ} (hT : 0 < T) {m : ℤ} (hm : m ≠ 0) (θ : ℝ) :
    ∫ t in (-T / 2)..(T / 2), Real.cos ((m : ℝ) * (2 * Real.pi / T) * t + θ) = 0 := by
  have hc : (m : ℝ) * (2 * Real.pi / T) ≠ 0 := by
    refine mul_ne_zero (Int.cast_ne_zero.mpr hm) ?_
    exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hT.ne'
  rw [integral_cos_linear_shift _ θ (-T / 2) (T / 2) hc]
  have hdiff : ((m : ℝ) * (2 * Real.pi / T) * (T / 2) + θ) -
      ((m : ℝ) * (2 * Real.pi / T) * (-T / 2) + θ) = (m : ℝ) * (2 * Real.pi) := by
    field_simp [hT.ne']
    ring
  have hper : Real.sin ((m : ℝ) * (2 * Real.pi / T) * (T / 2) + θ) =
      Real.sin ((m : ℝ) * (2 * Real.pi / T) * (-T / 2) + θ) := by
    have h1 : (m : ℝ) * (2 * Real.pi / T) * (T / 2) + θ =
        ((m : ℝ) * (2 * Real.pi / T) * (-T / 2) + θ) + m * (2 * Real.pi) := by
      linarith
    rw [h1, Real.sin_add_int_mul_two_pi]
  rw [hper, sub_self, zero_div]

/-- For $T > 0$ and any nonzero integer $m \neq 0$ and phase $\theta \in \mathbb{R}$,
$\int_{-T/2}^{T/2} \sin(m \frac{2\pi}{T} t + \theta)\,dt = 0$. -/
theorem integral_sin_int_freq_shift_period {T : ℝ} (hT : 0 < T) {m : ℤ} (hm : m ≠ 0) (θ : ℝ) :
    ∫ t in (-T / 2)..(T / 2), Real.sin ((m : ℝ) * (2 * Real.pi / T) * t + θ) = 0 := by
  have hc : (m : ℝ) * (2 * Real.pi / T) ≠ 0 := by
    refine mul_ne_zero (Int.cast_ne_zero.mpr hm) ?_
    exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hT.ne'
  rw [integral_sin_linear_shift _ θ (-T / 2) (T / 2) hc]
  have hdiff : ((m : ℝ) * (2 * Real.pi / T) * (T / 2) + θ) -
      ((m : ℝ) * (2 * Real.pi / T) * (-T / 2) + θ) = (m : ℝ) * (2 * Real.pi) := by
    field_simp [hT.ne']
    ring
  have hper : Real.cos ((m : ℝ) * (2 * Real.pi / T) * (T / 2) + θ) =
      Real.cos ((m : ℝ) * (2 * Real.pi / T) * (-T / 2) + θ) := by
    have h1 : (m : ℝ) * (2 * Real.pi / T) * (T / 2) + θ =
        ((m : ℝ) * (2 * Real.pi / T) * (-T / 2) + θ) + m * (2 * Real.pi) := by
      linarith
    rw [h1, Real.cos_add_int_mul_two_pi]
  rw [hper, sub_self, zero_div]

/-- For $T > 0$, $n \ge 1$, and phase $\theta \in \mathbb{R}$,
$\int_{-T/2}^{T/2} \cos(n \frac{2\pi}{T} t + \theta)\,dt = 0$. -/
theorem integral_cos_nat_freq_shift_period {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ∫ t in (-T / 2)..(T / 2), Real.cos ((n : ℝ) * (2 * Real.pi / T) * t + θ) = 0 := by
  have hm : (n : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  simpa using integral_cos_int_freq_shift_period hT hm θ

/-- For $T > 0$, $n \ge 1$, and phase $\theta \in \mathbb{R}$,
$\int_{-T/2}^{T/2} \sin(n \frac{2\pi}{T} t + \theta)\,dt = 0$. -/
theorem integral_sin_nat_freq_shift_period {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ∫ t in (-T / 2)..(T / 2), Real.sin ((n : ℝ) * (2 * Real.pi / T) * t + θ) = 0 := by
  have hm : (n : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  simpa using integral_sin_int_freq_shift_period hT hm θ

private lemma phase_add_eq (m k : ℕ) (ω t θ₁ θ₂ : ℝ) :
    (m * ω * t + θ₁) + (k * ω * t + θ₂) =
      (((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * ω * t + (θ₁ + θ₂) := by
  push_cast
  ring

private lemma phase_sub_eq (m k : ℕ) (ω t θ₁ θ₂ : ℝ) :
    (m * ω * t + θ₁) - (k * ω * t + θ₂) =
      (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * ω * t + (θ₁ - θ₂) := by
  push_cast
  ring

private lemma integral_cos_shifted_mul_cos_shifted {T : ℝ} (hT : 0 < T) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (θ₁ θ₂ : ℝ) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        Real.cos ((m : ℝ) * (2 * Real.pi / T) * t + θ₁) *
          Real.cos ((k : ℝ) * (2 * Real.pi / T) * t + θ₂) =
      if m = k then Real.cos (θ₁ - θ₂) else 0 := by
  let ω := 2 * Real.pi / T
  have hfun : (fun t ↦ Real.cos (m * ω * t + θ₁) * Real.cos (k * ω * t + θ₂)) =
      (fun t ↦ (1 / 2 : ℝ) * Real.cos (((m : ℤ) + (k : ℤ) : ℤ) * ω * t + (θ₁ + θ₂)) +
        (1 / 2 : ℝ) * Real.cos (((m : ℤ) - (k : ℤ) : ℤ) * ω * t + (θ₁ - θ₂))) := by
    ext t
    have hprod := Real.two_mul_cos_mul_cos (m * ω * t + θ₁) (k * ω * t + θ₂)
    rw [phase_add_eq, phase_sub_eq] at hprod
    linarith
  have hi1 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * Real.cos (((m : ℤ) + (k : ℤ) : ℤ) * ω * t + (θ₁ + θ₂)))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * Real.cos (((m : ℤ) - (k : ℤ) : ℤ) * ω * t + (θ₁ - θ₂)))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable _ _
  rw [hfun, integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum_ne : ((m : ℤ) + (k : ℤ)) ≠ 0 := by omega
  have h1 : ∫ t in (-T / 2)..(T / 2),
      Real.cos ((((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * ω * t + (θ₁ + θ₂)) = 0 :=
    integral_cos_int_freq_shift_period hT hsum_ne (θ₁ + θ₂)
  rw [h1, mul_zero, zero_add]
  by_cases hmk : m = k
  · subst hmk
    simp only [sub_self, Int.cast_zero, zero_mul, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, ↓reduceIte]
    field_simp [hT.ne']
    ring
  · have hdiff_ne : ((m : ℤ) - (k : ℤ)) ≠ 0 := by omega
    have h2 : ∫ t in (-T / 2)..(T / 2),
        Real.cos ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * ω * t + (θ₁ - θ₂)) = 0 :=
      integral_cos_int_freq_shift_period hT hdiff_ne (θ₁ - θ₂)
    have h2' : ∫ t in (-T / 2)..(T / 2),
        Real.cos (((m : ℝ) - (k : ℝ)) * ω * t + (θ₁ - θ₂)) = 0 := by
      simpa [Int.cast_sub] using h2
    simp [hmk, h2']

private lemma integral_sin_shifted_mul_cos_shifted {T : ℝ} (hT : 0 < T) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (θ₁ θ₂ : ℝ) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        Real.sin ((m : ℝ) * (2 * Real.pi / T) * t + θ₁) *
          Real.cos ((k : ℝ) * (2 * Real.pi / T) * t + θ₂) =
      if m = k then Real.sin (θ₁ - θ₂) else 0 := by
  let ω := 2 * Real.pi / T
  have hfun : (fun t ↦ Real.sin (m * ω * t + θ₁) * Real.cos (k * ω * t + θ₂)) =
      (fun t ↦ (1 / 2 : ℝ) * Real.sin (((m : ℤ) + (k : ℤ) : ℤ) * ω * t + (θ₁ + θ₂)) +
        (1 / 2 : ℝ) * Real.sin (((m : ℤ) - (k : ℤ) : ℤ) * ω * t + (θ₁ - θ₂))) := by
    ext t
    have hprod := Real.two_mul_sin_mul_cos (m * ω * t + θ₁) (k * ω * t + θ₂)
    rw [phase_add_eq, phase_sub_eq] at hprod
    linarith
  have hi1 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * Real.sin (((m : ℤ) + (k : ℤ) : ℤ) * ω * t + (θ₁ + θ₂)))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * Real.sin (((m : ℤ) - (k : ℤ) : ℤ) * ω * t + (θ₁ - θ₂)))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable _ _
  rw [hfun, integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum_ne : ((m : ℤ) + (k : ℤ)) ≠ 0 := by omega
  have h1 : ∫ t in (-T / 2)..(T / 2),
      Real.sin ((((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * ω * t + (θ₁ + θ₂)) = 0 :=
    integral_sin_int_freq_shift_period hT hsum_ne (θ₁ + θ₂)
  rw [h1, mul_zero, zero_add]
  by_cases hmk : m = k
  · subst hmk
    simp only [sub_self, Int.cast_zero, zero_mul, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, ↓reduceIte]
    field_simp [hT.ne']
    ring
  · have hdiff_ne : ((m : ℤ) - (k : ℤ)) ≠ 0 := by omega
    have h2 : ∫ t in (-T / 2)..(T / 2),
        Real.sin ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * ω * t + (θ₁ - θ₂)) = 0 :=
      integral_sin_int_freq_shift_period hT hdiff_ne (θ₁ - θ₂)
    have h2' : ∫ t in (-T / 2)..(T / 2),
        Real.sin (((m : ℝ) - (k : ℝ)) * ω * t + (θ₁ - θ₂)) = 0 := by
      simpa [Int.cast_sub] using h2
    simp [hmk, h2']

private lemma integral_sin_shifted_mul_sin_shifted {T : ℝ} (hT : 0 < T) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (θ₁ θ₂ : ℝ) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        Real.sin ((m : ℝ) * (2 * Real.pi / T) * t + θ₁) *
          Real.sin ((k : ℝ) * (2 * Real.pi / T) * t + θ₂) =
      if m = k then Real.cos (θ₁ - θ₂) else 0 := by
  let ω := 2 * Real.pi / T
  have hfun : (fun t ↦ Real.sin (m * ω * t + θ₁) * Real.sin (k * ω * t + θ₂)) =
      (fun t ↦ (1 / 2 : ℝ) * Real.cos (((m : ℤ) - (k : ℤ) : ℤ) * ω * t + (θ₁ - θ₂)) -
        (1 / 2 : ℝ) * Real.cos (((m : ℤ) + (k : ℤ) : ℤ) * ω * t + (θ₁ + θ₂))) := by
    ext t
    have hprod := Real.two_mul_sin_mul_sin (m * ω * t + θ₁) (k * ω * t + θ₂)
    rw [phase_add_eq, phase_sub_eq] at hprod
    linarith
  have hi1 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * Real.cos (((m : ℤ) - (k : ℤ) : ℤ) * ω * t + (θ₁ - θ₂)))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * Real.cos (((m : ℤ) + (k : ℤ) : ℤ) * ω * t + (θ₁ + θ₂)))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable _ _
  rw [hfun, integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum_ne : ((m : ℤ) + (k : ℤ)) ≠ 0 := by omega
  have h2 : ∫ t in (-T / 2)..(T / 2),
      Real.cos ((((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * ω * t + (θ₁ + θ₂)) = 0 :=
    integral_cos_int_freq_shift_period hT hsum_ne (θ₁ + θ₂)
  rw [h2, mul_zero, sub_zero]
  by_cases hmk : m = k
  · subst hmk
    simp only [sub_self, Int.cast_zero, zero_mul, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, ↓reduceIte]
    field_simp [hT.ne']
    ring
  · have hdiff_ne : ((m : ℤ) - (k : ℤ)) ≠ 0 := by omega
    have h1 : ∫ t in (-T / 2)..(T / 2),
        Real.cos ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * ω * t + (θ₁ - θ₂)) = 0 :=
      integral_cos_int_freq_shift_period hT hdiff_ne (θ₁ - θ₂)
    have h1' : ∫ t in (-T / 2)..(T / 2),
        Real.cos (((m : ℝ) - (k : ℝ)) * ω * t + (θ₁ - θ₂)) = 0 := by
      simpa [Int.cast_sub] using h1
    simp [hmk, h1']

/-- Orthonormality of the fractional cosine basis functions $\varphi_{1,n}^\alpha$ on
$[-T/2, T/2]$ with weight $2/T$. -/
theorem integral_fracBasisCos_mul_fracBasisCos (α : ℝ) {T : ℝ} (hT : 0 < T) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fracBasisCos α m (2 * Real.pi / T) t * fracBasisCos α k (2 * Real.pi / T) t =
      if m = k then 1 else 0 := by
  simpa [fracBasisCos_apply] using
    integral_cos_shifted_mul_cos_shifted hT hm hk (Real.pi * α / 2) (Real.pi * α / 2)

/-- Orthonormality of the fractional sine basis functions $\varphi_{2,n}^\alpha$ on
$[-T/2, T/2]$ with weight $2/T$. -/
theorem integral_fracBasisSin_mul_fracBasisSin (α : ℝ) {T : ℝ} (hT : 0 < T) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fracBasisSin α m (2 * Real.pi / T) t * fracBasisSin α k (2 * Real.pi / T) t =
      if m = k then 1 else 0 := by
  simpa [fracBasisSin_apply] using
    integral_sin_shifted_mul_sin_shifted hT hm hk (Real.pi * α / 2) (Real.pi * α / 2)

/-- Mutual orthogonality of $\varphi_{1,m}^\alpha$ and $\varphi_{2,k}^\alpha$ on
$[-T/2, T/2]$. -/
theorem integral_fracBasisCos_mul_fracBasisSin (α : ℝ) {T : ℝ} (hT : 0 < T) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fracBasisCos α m (2 * Real.pi / T) t * fracBasisSin α k (2 * Real.pi / T) t = 0 := by
  have hcomm :
      (fun t ↦ fracBasisCos α m (2 * Real.pi / T) t * fracBasisSin α k (2 * Real.pi / T) t) =
      (fun t ↦ Real.sin ((k : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2) *
        Real.cos ((m : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2)) := by
    ext t; simp [fracBasisCos_apply, fracBasisSin_apply, mul_comm]
  rw [hcomm, integral_sin_shifted_mul_cos_shifted hT hk hm (Real.pi * α / 2) (Real.pi * α / 2)]
  simp

/-- Mixed inner product $\frac{2}{T}\int_{-T/2}^{T/2} \varphi_{1,m}^\alpha(t)\cos(k\omega t)\,dt =
\delta_{m,k}\cos(\pi\alpha/2)$ used in Theorem 1 (Eq. (17)). -/
theorem integral_fracBasisCos_mul_cos (α : ℝ) {T : ℝ} (hT : 0 < T) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fracBasisCos α m (2 * Real.pi / T) t * classicalBasisCos k (2 * Real.pi / T) t =
      if m = k then Real.cos (Real.pi * α / 2) else 0 := by
  simpa [fracBasisCos_apply, classicalBasisCos_apply] using
    integral_cos_shifted_mul_cos_shifted hT hm hk (Real.pi * α / 2) 0

/-- Mixed inner product $\frac{2}{T}\int_{-T/2}^{T/2} \varphi_{2,m}^\alpha(t)\cos(k\omega t)\,dt =
\delta_{m,k}\sin(\pi\alpha/2)$ used in Theorem 1 (Eq. (17)). -/
theorem integral_fracBasisSin_mul_cos (α : ℝ) {T : ℝ} (hT : 0 < T) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fracBasisSin α m (2 * Real.pi / T) t * classicalBasisCos k (2 * Real.pi / T) t =
      if m = k then Real.sin (Real.pi * α / 2) else 0 := by
  simpa [fracBasisSin_apply, classicalBasisCos_apply] using
    integral_sin_shifted_mul_cos_shifted hT hm hk (Real.pi * α / 2) 0

/-- Mixed inner product $\frac{2}{T}\int_{-T/2}^{T/2} \varphi_{1,m}^\alpha(t)\sin(k\omega t)\,dt =
-\delta_{m,k}\sin(\pi\alpha/2)$ used in Theorem 1 (Eq. (18)). -/
theorem integral_fracBasisCos_mul_sin (α : ℝ) {T : ℝ} (hT : 0 < T) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fracBasisCos α m (2 * Real.pi / T) t * classicalBasisSin k (2 * Real.pi / T) t =
      if m = k then -Real.sin (Real.pi * α / 2) else 0 := by
  have hcomm :
      (fun t ↦ fracBasisCos α m (2 * Real.pi / T) t * classicalBasisSin k (2 * Real.pi / T) t) =
      (fun t ↦ Real.sin ((k : ℝ) * (2 * Real.pi / T) * t + 0) *
        Real.cos ((m : ℝ) * (2 * Real.pi / T) * t + Real.pi * α / 2)) := by
    ext t; simp [fracBasisCos_apply, classicalBasisSin_apply, mul_comm]
  rw [hcomm, integral_sin_shifted_mul_cos_shifted hT hk hm 0 (Real.pi * α / 2)]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hkm : k ≠ m := Ne.symm hmk
    simp [hmk, hkm]

/-- Mixed inner product $\frac{2}{T}\int_{-T/2}^{T/2} \varphi_{2,m}^\alpha(t)\sin(k\omega t)\,dt =
\delta_{m,k}\cos(\pi\alpha/2)$ used in Theorem 1 (Eq. (18)). -/
theorem integral_fracBasisSin_mul_sin (α : ℝ) {T : ℝ} (hT : 0 < T) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fracBasisSin α m (2 * Real.pi / T) t * classicalBasisSin k (2 * Real.pi / T) t =
      if m = k then Real.cos (Real.pi * α / 2) else 0 := by
  simpa [fracBasisSin_apply, classicalBasisSin_apply] using
    integral_sin_shifted_mul_sin_shifted hT hm hk (Real.pi * α / 2) 0

end Papers.arxiv_2212_00049

end

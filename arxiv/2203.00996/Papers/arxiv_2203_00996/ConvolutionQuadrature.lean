module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ebraheem Aldahham, Lehel Banjai, "A
   modified convolution quadrature combined with the method of fundamental solutions and
   Galerkin BEM for acoustic scattering", arXiv:2203.00996, https://arxiv.org/abs/2203.00996.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Prod

/-!
# One-Sided Causal Convolutions, Laplace/Bromwich Calculus, and Standard Convolution Quadrature

This module formalizes the continuous and discrete convolution quadrature (CQ) foundations under
standard Lean axioms for `arXiv:2203.00996v1` (Section 2):

1. **One-sided causal convolutions and Laplace/Bromwich calculus**: `causalConvolution`,
   `oneSidedLaplace`, Fubini Laplace convolution theorem, smooth vanishing-at-zero Laplace decay
   bound via repeated convolution, Fourier–Bromwich inversion on causal $C^2$ data, and
   `operationalConv` continuity, abscissa shift invariance, and causal vanishing under power-law
   decay $\nu < -1$.
2. **Second-order A-stable linear multistep generating functions**: `bdf2Symbol`,
   `trapezoidalSymbol`, `cqDiscreteSymbol`, explicit cubic Taylor error bounds
   $\|\delta(e^{-z}) - z\| \le 2 \|z\|^3$ and $\mathcal{O}(z^3)$ asymptotics, and strict right
   half-plane A-stability $\mathrm{Re}\,\delta(\zeta) > 0$ on $\|\zeta\| < 1$.
3. **Standard convolution quadrature**: `cqContour`, `cqWeight` (Cauchy circle integral and
   unit-disk Taylor series representations), `cqDiscrete`, `cqDiscreteSeq`, contour-to-discrete
   identity at grid points $t_n = n \Delta t$, Cauchy composition rule, and lower-triangular
   discrete inversion equivalence.

Lubich's $\mathcal{O}(\Delta t^2)$ operational error bound and Section 3 modified convolution
quadrature are formalized in `Papers/arxiv_2203_00996/ModifiedCQ.lean`.

## Main declarations

- `Papers.arxiv_2203_00996.causalConvolution`, `Papers.arxiv_2203_00996.oneSidedLaplace`,
  `Papers.arxiv_2203_00996.operationalConv`
- `Papers.arxiv_2203_00996.oneSidedLaplace_causalConvolution`,
  `Papers.arxiv_2203_00996.norm_oneSidedLaplace_le_of_iteratedDeriv_zero`,
  `Papers.arxiv_2203_00996.bromwichHalfPlane_oneSidedLaplace_eq`,
  `Papers.arxiv_2203_00996.continuous_and_causal_operationalConv_of_rpow_decay`
- `Papers.arxiv_2203_00996.bdf2Symbol`, `Papers.arxiv_2203_00996.trapezoidalSymbol`,
  `Papers.arxiv_2203_00996.cqDiscreteSymbol`
- `Papers.arxiv_2203_00996.cqContour`, `Papers.arxiv_2203_00996.cqWeight`,
  `Papers.arxiv_2203_00996.cqDiscrete`, `Papers.arxiv_2203_00996.cqDiscreteSeq`,
  `Papers.arxiv_2203_00996.cqContour_eq_cqDiscrete`,
  `Papers.arxiv_2203_00996.cqWeight_mul`,
  `Papers.arxiv_2203_00996.cqDiscreteSeq_comp`,
  `Papers.arxiv_2203_00996.cqDiscreteSeq_eq_iff_inv`

## Source correspondence

In `template.tex`:

- Section 2 (lines 153–175): `causalConvolution`, `oneSidedLaplace`,
  `oneSidedLaplace_causalConvolution`, `operationalConv`,
  `continuous_and_causal_operationalConv_of_rpow_decay`,
  `norm_oneSidedLaplace_le_of_iteratedDeriv_zero`,
  `continuous_and_zero_operationalConv_of_smooth_causal`
- Section 2 (Eqs. (2.1)–(2.3), lines 177–203): `bdf2Symbol`,
  `trapezoidalSymbol`, `cqDiscreteSymbol`, `cqContour`, `norm_bdf2Symbol_exp_neg_sub_le`,
  `isBigO_bdf2Symbol_exp_neg_sub`, `norm_trapezoidalSymbol_exp_neg_sub_le`,
  `isBigO_trapezoidalSymbol_exp_neg_sub`, `re_bdf2Symbol_exp_neg_pos`,
  `re_trapezoidalSymbol_exp_neg_pos`
- Section 2 (lines 205–220): `cqWeight`, `cqWeight_eq_circleIntegral`, `hasSum_cqWeight`,
  `cqDiscrete`, `cqDiscreteSeq`, `cqContour_eq_cqDiscrete`, `cqWeight_mul`,
  `cqDiscreteSeq_comp`, `cqDiscreteSeq_eq_iff_inv`

## Formalization Notes

None in the standard Section 2 definitions and theorems in this module; see
`Papers/arxiv_2203_00996/ModifiedCQ.lean` for the Section 3 Bromwich exponent erratum.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_00996

open Complex Filter MeasureTheory Set
open scoped Asymptotics ContDiff FourierTransform Nat Real Topology

/-! ### Section 2: One-Sided Causal Convolutions and Laplace/Bromwich Calculus -/

/-- The one-sided causal convolution $(k * g)(t) = \int_0^t k(t - \tau) g(\tau)\,d\tau$,
defined via the Bochner integral over $(0, t]$ so that it vanishes automatically for $t \le 0$. -/
@[expose] def causalConvolution (k g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ τ in Ioc 0 t, k (t - τ) * g τ

/-- Definitional unfolding of `causalConvolution`. -/
lemma causalConvolution_def (k g : ℝ → ℂ) (t : ℝ) :
    causalConvolution k g t = ∫ τ in Ioc 0 t, k (t - τ) * g τ := rfl

/-- Causal vanishing of `causalConvolution` for $t \le 0$. -/
@[simp, grind =]
lemma causalConvolution_eq_zero_of_nonpos (k g : ℝ → ℂ) {t : ℝ} (ht : t ≤ 0) :
    causalConvolution k g t = 0 := by
  rw [causalConvolution_def, Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]

/-- For $0 \le t$, `causalConvolution` agrees with $\int_0^t k(t - \tau) g(\tau)\,d\tau$. -/
lemma causalConvolution_eq_intervalIntegral (k g : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    causalConvolution k g t = ∫ τ in (0 : ℝ)..t, k (t - τ) * g τ :=
  (intervalIntegral.integral_of_le ht).symm

/-- `causalConvolution` with a zero left kernel vanishes identically. -/
@[simp, grind =]
lemma causalConvolution_zero_left (g : ℝ → ℂ) (t : ℝ) :
    causalConvolution (fun _ ↦ 0) g t = 0 := by simp [causalConvolution_def]

/-- `causalConvolution` with a zero right input vanishes identically. -/
@[simp, grind =]
lemma causalConvolution_zero_right (k : ℝ → ℂ) (t : ℝ) :
    causalConvolution k (fun _ ↦ 0) t = 0 := by simp [causalConvolution_def]

/-- Left scalar linearity of `causalConvolution`. -/
@[simp]
lemma causalConvolution_const_mul_left (c : ℂ) (k g : ℝ → ℂ) (t : ℝ) :
    causalConvolution (fun τ ↦ c * k τ) g t = c * causalConvolution k g t := by
  simp only [causalConvolution_def, mul_assoc, integral_const_mul]

/-- Right scalar linearity of `causalConvolution`. -/
@[simp]
lemma causalConvolution_const_mul_right (c : ℂ) (k g : ℝ → ℂ) (t : ℝ) :
    causalConvolution k (fun τ ↦ c * g τ) t = c * causalConvolution k g t := by
  have h : (fun τ ↦ k (t - τ) * (c * g τ)) = fun τ ↦ c * (k (t - τ) * g τ) := by ext; ring
  rw [causalConvolution_def, h, integral_const_mul, ← causalConvolution_def]

/-- Additivity of `causalConvolution` in the right argument under integrability on $(0, t]$. -/
lemma causalConvolution_add_right {k g₁ g₂ : ℝ → ℂ} {t : ℝ}
    (h₁ : IntegrableOn (fun τ ↦ k (t - τ) * g₁ τ) (Ioc 0 t))
    (h₂ : IntegrableOn (fun τ ↦ k (t - τ) * g₂ τ) (Ioc 0 t)) :
    causalConvolution k (fun τ ↦ g₁ τ + g₂ τ) t =
      causalConvolution k g₁ t + causalConvolution k g₂ t := by
  simp only [causalConvolution_def, mul_add, integral_add h₁ h₂]

/-- The unilateral Laplace transform $\mathcal{L}\{g\}(s) = \int_0^\infty e^{-s t} g(t)\,dt$
on $(0, \infty)$. -/
@[expose] def oneSidedLaplace (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * g t

/-- Definitional unfolding of `oneSidedLaplace`. -/
lemma oneSidedLaplace_def (g : ℝ → ℂ) (s : ℂ) :
    oneSidedLaplace g s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * g t := rfl

/-- `oneSidedLaplace` agrees with the integral over $[0, \infty)$. -/
lemma oneSidedLaplace_eq_integral_Ici (g : ℝ → ℂ) (s : ℂ) :
    oneSidedLaplace g s = ∫ t in Ici (0 : ℝ), Complex.exp (-s * t) * g t :=
  integral_Ici_eq_integral_Ioi.symm

/-- `oneSidedLaplace` of the zero function is zero. -/
@[simp, grind =]
lemma oneSidedLaplace_zero (s : ℂ) : oneSidedLaplace (fun _ ↦ 0) s = 0 := by
  simp [oneSidedLaplace_def]

/-- Scalar multiplication commutes with `oneSidedLaplace`. -/
@[simp]
lemma oneSidedLaplace_const_mul (c : ℂ) (g : ℝ → ℂ) (s : ℂ) :
    oneSidedLaplace (fun t ↦ c * g t) s = c * oneSidedLaplace g s := by
  have h : (fun t : ℝ ↦ Complex.exp (-s * t) * (c * g t)) =
      fun t : ℝ ↦ c * (Complex.exp (-s * t) * g t) := by ext; ring
  rw [oneSidedLaplace_def, h, integral_const_mul, ← oneSidedLaplace_def]

/-- Additivity of `oneSidedLaplace` under integrability on $(0, \infty)$. -/
lemma oneSidedLaplace_add {g₁ g₂ : ℝ → ℂ} {s : ℂ}
    (h₁ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * g₁ t) (Ioi 0))
    (h₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * g₂ t) (Ioi 0)) :
    oneSidedLaplace (fun t ↦ g₁ t + g₂ t) s =
      oneSidedLaplace g₁ s + oneSidedLaplace g₂ s := by
  simp only [oneSidedLaplace_def, mul_add, integral_add h₁ h₂]

/-- Laplace transform of the constant function $1$ on $\{\mathrm{Re}(s) > 0\}$. -/
@[simp]
lemma oneSidedLaplace_const_one {s : ℂ} (hs : 0 < s.re) :
    oneSidedLaplace (fun _ ↦ 1) s = s⁻¹ := by
  have hneg : (-s).re < 0 := by simpa using hs
  rw [oneSidedLaplace_def]
  simp only [mul_one, integral_exp_mul_complex_Ioi hneg 0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, div_neg, neg_div]
  ring

/-- Recovery of $F$ via `oneSidedLaplace` applied to `bromwichHalfPlane`. -/
theorem oneSidedLaplace_bromwichHalfPlane_eq {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) {s : ℂ} (hs : σ₀ < s.re) :
    oneSidedLaplace (bromwichHalfPlane σ F) s = F s :=
  integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hF hσ hs

/-- **Laplace convolution theorem** (integrability and multiplicative identity): if
$t \mapsto e^{-s t} k(t)$ and $t \mapsto e^{-s t} g(t)$ are integrable on $(0, \infty)$, then
$t \mapsto e^{-s t} (k * g)(t)$ is integrable on $(0, \infty)$ and
$\mathcal{L}\{k * g\}(s) = \mathcal{L}\{k\}(s)\,\mathcal{L}\{g\}(s)$. -/
theorem integrableOn_and_oneSidedLaplace_causalConvolution {k g : ℝ → ℂ} {s : ℂ}
    (hk : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * k t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * g t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * causalConvolution k g t) (Ioi 0) ∧
      oneSidedLaplace (causalConvolution k g) s =
        oneSidedLaplace k s * oneSidedLaplace g s := by
  let k₀ : ℝ → ℂ := indicator (Ioi 0) (fun u ↦ Complex.exp (-s * u) * k u)
  let g₀ : ℝ → ℂ := indicator (Ioi 0) (fun τ ↦ Complex.exp (-s * τ) * g τ)
  have hk₀ : Integrable k₀ volume := (integrable_indicator_iff measurableSet_Ioi).mpr hk
  have hg₀ : Integrable g₀ volume := (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have hprod : Integrable (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ p.2) (volume.prod volume) :=
    hk₀.mul_prod hg₀
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1 - p.2, p.2)
      invFun := fun p ↦ (p.1 + p.2, p.2)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by simp
      measurable_toFun := measurable_fst.sub measurable_snd |>.prodMk measurable_snd
      measurable_invFun := measurable_fst.add measurable_snd |>.prodMk measurable_snd }
  have hmp_sub : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    measurePreserving_sub_prod volume volume
  let H : ℝ × ℝ → ℂ := fun p ↦ k₀ (p.1 - p.2) * g₀ p.2
  have hH_eq : H = (fun p : ℝ × ℝ ↦ k₀ p.1 * g₀ p.2) ∘ e := rfl
  have hH_int : Integrable H (volume.prod volume) := hH_eq ▸
    hmp_sub.integrable_comp_of_integrable hprod
  have hH_val : ∫ p : ℝ × ℝ, H p = oneSidedLaplace k s * oneSidedLaplace g s := by
    have hcomp := hmp_sub.integral_comp e.measurableEmbedding (fun q : ℝ × ℝ ↦ k₀ q.1 * g₀ q.2)
    change (∫ p : ℝ × ℝ, H p ∂(volume.prod volume)) =
      ∫ y : ℝ × ℝ, k₀ y.1 * g₀ y.2 ∂(volume.prod volume) at hcomp
    have hprod_val := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      k₀ g₀
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hvol, hcomp, hprod_val]
    simp only [k₀, g₀, integral_indicator measurableSet_Ioi, oneSidedLaplace_def]
  have hslice : ∀ t : ℝ, (∫ τ : ℝ, H (t, τ)) =
      indicator (Ioi 0) (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * causalConvolution k g u) t := by
    intro t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (Set.mem_Ioi.mpr ht)]
      have hcongr : (fun τ : ℝ ↦ H (t, τ)) =
          indicator (Ioo 0 t) (fun τ : ℝ ↦ Complex.exp (-s * t) * (k (t - τ) * g τ)) := by
        ext τ
        by_cases hτ : τ ∈ Ioo 0 t
        · simp only [H, k₀, g₀, indicator_of_mem hτ,
            indicator_of_mem (Set.mem_Ioi.mpr (sub_pos.mpr hτ.2)),
            indicator_of_mem (Set.mem_Ioi.mpr hτ.1)]
          rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring
        · rw [indicator_of_notMem hτ]
          simp only [mem_Ioo, not_and_or, not_lt] at hτ
          rcases hτ with hτ0 | htτ
          · have hg0 : g₀ τ = 0 :=
              indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr hτ0)) _
            simp [H, hg0]
          · have hk0 : k₀ (t - τ) = 0 :=
              indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr (sub_nonpos.mpr htτ))) _
            simp [H, hk0]
      rw [hcongr, integral_indicator measurableSet_Ioo, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← causalConvolution_def]
    · rw [indicator_of_notMem (Set.mem_Ioi.not.mpr ht)]
      have hzero : (fun τ : ℝ ↦ H (t, τ)) = 0 := by
        ext τ
        by_cases hτ : 0 < τ
        · have hnt : ¬ 0 < t - τ := not_lt.mpr (by linarith [not_lt.mp ht])
          have hk0 : k₀ (t - τ) = 0 := indicator_of_notMem (Set.mem_Ioi.not.mpr hnt) _
          simp [H, hk0]
        · have hg0 : g₀ τ = 0 := indicator_of_notMem (Set.mem_Ioi.not.mpr hτ) _
          simp [H, hg0]
      simp [hzero]
  have hint_f : Integrable (fun t : ℝ ↦ ∫ τ : ℝ, H (t, τ)) volume := hH_int.integral_prod_left
  rw [funext hslice, integrable_indicator_iff measurableSet_Ioi] at hint_f
  refine ⟨hint_f, ?_⟩
  have hfub := integral_prod H hH_int
  simp_rw [hslice] at hfub
  change (∫ z : ℝ × ℝ, H z) = _ at hfub
  rw [hH_val, integral_indicator measurableSet_Ioi] at hfub
  exact hfub.symm

/-- **Laplace convolution theorem**:
$\mathcal{L}\{k * g\}(s) = \mathcal{L}\{k\}(s)\,\mathcal{L}\{g\}(s)$ whenever both unilateral
Laplace integrals converge absolutely at $s$. -/
theorem oneSidedLaplace_causalConvolution {k g : ℝ → ℂ} {s : ℂ}
    (hk : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * k t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * g t) (Ioi 0)) :
    oneSidedLaplace (causalConvolution k g) s =
      oneSidedLaplace k s * oneSidedLaplace g s :=
  (integrableOn_and_oneSidedLaplace_causalConvolution hk hg).2

private lemma cexp_norm_mul_le_of_re_ge {σ : ℝ} {s : ℂ} (hs : σ ≤ s.re) {t : ℝ} (ht : 0 < t)
    (w : ℂ) : ‖Complex.exp (-s * t) * w‖ ≤ Real.exp (-σ * t) * ‖w‖ := by
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) ht.le)) (norm_nonneg w)

private lemma integrableOn_cexp_of_norm_integrable {σ : ℝ} {s : ℂ} {f : ℝ → ℂ}
    (hs : σ ≤ s.re) (hmeas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0) :=
  hint.mono'
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).aestronglyMeasurable.mul hmeas)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ cexp_norm_mul_le_of_re_ge hs ht (f t))

private lemma step_down_laplace_deriv {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hint' : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖deriv f t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖f t‖) (Ioi 0) ∧
      ∀ s : ℂ, σ ≤ s.re → oneSidedLaplace f s = s⁻¹ * oneSidedLaplace (deriv f) s := by
  have hcd_deriv : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hconv_eq : ∀ t : ℝ, 0 < t → causalConvolution (fun _ ↦ 1) (deriv f) t = f t := by
    intro t ht
    rw [causalConvolution_eq_intervalIntegral _ _ ht.le]
    simp only [one_mul]
    have hd : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt f (deriv f x) x :=
      fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcd_deriv.intervalIntegrable 0 t),
      hf0, sub_zero]
  have hk_σ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * t) * (1 : ℂ)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_complex_Ioi (a := -(σ : ℂ)) (by simpa using hσ) 0
  have hg_σ : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * t) * ((‖deriv f t‖ : ℝ) : ℂ)) (Ioi 0) :=
    hint'.mono'
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(σ : ℂ) * t) * ((‖deriv f t‖ : ℝ) : ℂ)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
        rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
  have hconv_norm_int := (integrableOn_and_oneSidedLaplace_causalConvolution hk_σ hg_σ).1
  have hint_f : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖f t‖) (Ioi 0) := by
    refine hconv_norm_int.norm.mono'
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-σ * t) * ‖f t‖).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_exp,
      Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← hconv_eq t ht, causalConvolution_def, causalConvolution_def]
    have hnorm_int : IntegrableOn (fun τ : ℝ ↦ ‖deriv f τ‖) (Ioc 0 t) :=
      (hcd_deriv.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hcast : ((∫ τ in Ioc 0 t, ‖deriv f τ‖ : ℝ) : ℂ) =
        ∫ τ in Ioc 0 t, (1 : ℂ) * ((‖deriv f τ‖ : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply, one_mul] using
        (Complex.ofRealCLM.integral_comp_comm hnorm_int).symm
    calc ‖∫ τ in Ioc 0 t, (1 : ℂ) * deriv f τ‖
        ≤ ∫ τ in Ioc 0 t, ‖deriv f τ‖ := by
          simpa using norm_integral_le_integral_norm (fun τ : ℝ ↦ deriv f τ)
      _ = ‖((∫ τ in Ioc 0 t, ‖deriv f τ‖ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc
            fun _ _ ↦ norm_nonneg _)]
      _ = ‖∫ τ in Ioc 0 t, (1 : ℂ) * ((‖deriv f τ‖ : ℝ) : ℂ)‖ := by rw [hcast]
  refine ⟨hint_f, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s.re := hσ.trans_le hs
  have hk_s : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (1 : ℂ)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs_pos) 0
  have hg_s := integrableOn_cexp_of_norm_integrable hs hcd_deriv.aestronglyMeasurable hint'
  have hlap := oneSidedLaplace_causalConvolution hk_s hg_s
  rw [oneSidedLaplace_const_one hs_pos] at hlap
  rw [← hlap, oneSidedLaplace_def, oneSidedLaplace_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hconv_eq t ht]

/-- **Iterated Laplace derivative identity and integrability**: if $g \in C^m(\mathbb{R})$
satisfies $g^{(j)}(0) = 0$ for all $j < m$ and $t \mapsto e^{-\sigma t} \|g^{(m)}(t)\|$ is
integrable on $(0, \infty)$ ($\sigma > 0$), then $t \mapsto e^{-\sigma t} \|g(t)\|$ is integrable
on $(0, \infty)$ and $\mathcal{L}\{g\}(s) = s^{-m} \mathcal{L}\{g^{(m)}\}(s)$ for all
$\mathrm{Re}(s) \ge \sigma$. -/
theorem integrableOn_and_oneSidedLaplace_eq_of_iteratedDeriv_zero {σ : ℝ} (hσ : 0 < σ)
    {m : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ m g) (h0 : ∀ j < m, iteratedDeriv j g 0 = 0)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖iteratedDeriv m g t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖g t‖) (Ioi 0) ∧
      ∀ s : ℂ, σ ≤ s.re →
        oneSidedLaplace g s = s⁻¹ ^ m * oneSidedLaplace (iteratedDeriv m g) s := by
  induction m generalizing g with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul] at hint ⊢
    exact ⟨hint, fun _ _ ↦ by simp⟩
  | succ m ih =>
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hderiv_cd : ContDiff ℝ m (deriv g) := by
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 by norm_cast] at hg
      exact (contDiff_succ_iff_deriv.mp hg).2.2
    have hderiv_0 : ∀ j < m, iteratedDeriv j (deriv g) 0 = 0 := fun j hj ↦ by
      rw [← iteratedDeriv_succ']; exact h0 (j + 1) (Nat.succ_lt_succ hj)
    have hderiv_int :
        IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖iteratedDeriv m (deriv g) t‖) (Ioi 0) := by
      simpa only [← iteratedDeriv_succ'] using hint
    obtain ⟨hint_dg, hlap_dg⟩ := ih hderiv_cd hderiv_0 hderiv_int
    obtain ⟨hint_g, hlap_g⟩ := step_down_laplace_deriv hσ hg1 (by simpa using h0 0 m.succ_pos)
      hint_dg
    refine ⟨hint_g, fun s hs ↦ ?_⟩
    rw [hlap_g s hs, hlap_dg s hs, ← iteratedDeriv_succ', pow_succ', mul_assoc]

/-- **Smooth vanishing-at-zero Laplace decay bound**: if $g \in C^m(\mathbb{R})$ satisfies
$g^{(j)}(0) = 0$ for all $j < m$ and $t \mapsto e^{-\sigma t} \|g^{(m)}(t)\|$ is integrable on
$(0, \infty)$ ($\sigma > 0$), then for all $\mathrm{Re}(s) \ge \sigma$,
$$\|\mathcal{L}\{g\}(s)\| \le \|s\|^{-m} \int_0^\infty e^{-\sigma t} \|g^{(m)}(t)\|\,dt.$$ -/
theorem norm_oneSidedLaplace_le_of_iteratedDeriv_zero {σ : ℝ} (hσ : 0 < σ)
    {m : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ m g) (h0 : ∀ j < m, iteratedDeriv j g 0 = 0)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖iteratedDeriv m g t‖) (Ioi 0))
    {s : ℂ} (hs : σ ≤ s.re) :
    ‖oneSidedLaplace g s‖ ≤
      ‖s‖⁻¹ ^ m * ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * ‖iteratedDeriv m g t‖ := by
  rw [(integrableOn_and_oneSidedLaplace_eq_of_iteratedDeriv_zero hσ hg h0 hint).2 s hs,
    norm_mul, norm_pow, norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [oneSidedLaplace_def]
  exact norm_integral_le_of_norm_le hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      cexp_norm_mul_le_of_re_ge hs ht (iteratedDeriv m g t))

/-- Continuity of `oneSidedLaplace g` on $\{\mathrm{Re}(s) \ge \sigma\}$. -/
theorem continuousOn_oneSidedLaplace {σ : ℝ} {g : ℝ → ℂ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖g t‖) (Ioi 0)) :
    ContinuousOn (oneSidedLaplace g) {s : ℂ | σ ≤ s.re} :=
  MeasureTheory.continuousOn_of_dominated
    (bound := fun t : ℝ ↦ Real.exp (-σ * t) * ‖g t‖)
    (fun s _ ↦ ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * t)).aestronglyMeasurable).mul hmeas)
    (fun _ hs ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      cexp_norm_mul_le_of_re_ge hs ht (g t))
    hint (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ Continuous.continuousOn
      (by fun_prop))

/-- Holomorphy of `oneSidedLaplace g` on $\{\mathrm{Re}(s) > \sigma\}$. -/
theorem differentiableOn_oneSidedLaplace {σ : ℝ} {g : ℝ → ℂ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖g t‖) (Ioi 0)) :
    DifferentiableOn ℂ (oneSidedLaplace g) {s : ℂ | σ < s.re} := by
  intro s₀ hs₀
  let δ : ℝ := (s₀.re - σ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hs₀)
  have hsub_ball : ∀ s ∈ Metric.ball s₀ δ, σ + δ ≤ s.re := fun s hs ↦ by
    have h1 : ‖s - s₀‖ < δ := by simpa [dist_eq_norm] using hs
    have h2 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa using Complex.abs_re_le_norm (s - s₀)
    have h3 : s₀.re - δ < s.re := by linarith [abs_lt.mp (h2.trans_lt h1)]
    dsimp [δ] at h3 ⊢; linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Ioi 0))
    (F := fun (s : ℂ) (t : ℝ) ↦ Complex.exp (-s * t) * g t)
    (F' := fun (s : ℂ) (t : ℝ) ↦ (-(t : ℂ) * Complex.exp (-s * t)) * g t)
    (bound := fun t : ℝ ↦ δ⁻¹ * (Real.exp (-σ * t) * ‖g t‖))
    (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun s ↦ ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * t)).aestronglyMeasurable).mul hmeas)
    (integrableOn_cexp_of_norm_integrable hs₀.le hmeas hint)
    (((by fun_prop : Continuous fun t : ℝ ↦
      -(t : ℂ) * Complex.exp (-s₀ * t)).aestronglyMeasurable).mul hmeas)
    ?_ (hint.const_mul δ⁻¹) ?_).2.differentiableAt.differentiableWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht s hs ↦ ?_
    have ht_pos : 0 < t := ht
    have hs_re : σ + δ ≤ s.re := hsub_ball s hs
    have hte : t * Real.exp (-δ * t) ≤ δ⁻¹ := by
      have h1 : δ * t ≤ Real.exp (δ * t) := (le_add_of_nonneg_right zero_le_one).trans
        (by simpa [add_comm] using Real.add_one_le_exp (δ * t))
      calc t * Real.exp (-δ * t) = t / Real.exp (δ * t) := by
            rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
        _ ≤ δ⁻¹ := (div_le_iff₀ (Real.exp_pos _)).mpr
            (by simpa [inv_mul_cancel_left₀ hδ.ne'] using (inv_le_inv₀ (Real.exp_pos _)
              (by positivity)).mp (inv_anti₀ (by positivity) h1) |> fun _ ↦
                by calc t = δ⁻¹ * (δ * t) := by field_simp [hδ.ne']
                  _ ≤ δ⁻¹ * Real.exp (δ * t) := mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    calc t * Real.exp (-s.re * t) * ‖g t‖
        ≤ t * Real.exp (-(σ + δ) * t) * ‖g t‖ := by gcongr
      _ = (t * Real.exp (-δ * t)) * (Real.exp (-σ * t) * ‖g t‖) := by
          rw [show -(σ + δ) * t = -δ * t + -σ * t by ring, Real.exp_add]; ring
      _ ≤ δ⁻¹ * (Real.exp (-σ * t) * ‖g t‖) :=
          mul_le_mul_of_nonneg_right hte (by positivity)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ s _ ↦ ?_
    have hd : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) s := by
      simpa using (hasDerivAt_id s).neg.mul_const (t : ℂ)
    exact (hd.cexp.mul_const (g t)).congr_deriv (by ring)

/-- If $g \in C^m(\mathbb{R})$ vanishes on $(-\infty, 0]$, then $g^{(j)}(0) = 0$ for all
$j \le m$. -/
lemma iteratedDeriv_zero_of_causal {m : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ m g)
    (hcausal : ∀ t : ℝ, t ≤ 0 → g t = 0) {j : ℕ} (hj : j ≤ m) :
    iteratedDeriv j g 0 = 0 := by
  have hzero_on : EqOn g 0 (Iio 0) := fun t ht ↦ hcausal t ht.le
  have hit_on := hzero_on.iteratedDeriv_of_isOpen isOpen_Iio j
  have hcont : Continuous (iteratedDeriv j g) :=
    hg.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have htend : Tendsto (iteratedDeriv j g) (𝓝[<] 0) (𝓝 (iteratedDeriv j g 0)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend0 : Tendsto (iteratedDeriv j g) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hit_on ht]; rcases j with _ | j <;> simp)
  exact tendsto_nhds_unique htend htend0

/-- Exponential shift identity for `bromwichHalfPlane`: multiplying the frequency integrand by
$e^{-s \tau}$ translates time by $-\tau$. -/
lemma bromwichHalfPlane_cexp_neg_mul (σ : ℝ) (F : ℂ → ℂ) (τ t : ℝ) :
    bromwichHalfPlane σ (fun s ↦ Complex.exp (-s * τ) * F s) t =
      bromwichHalfPlane σ F (t - τ) :=
  verticalLineIntegral_congr fun _ ↦ by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- **Bromwich inversion for smooth causal data**: if $g \in C^2(\mathbb{R})$ vanishes on
$(-\infty, 0]$ and $t \mapsto e^{-\sigma t} \|g''(t)\|$ is integrable on $(0, \infty)$ for
$\sigma > 0$, then $\mathcal{B}_\sigma(\mathcal{L}\{g\})(t) = g(t)$ for all $t \in \mathbb{R}$. -/
theorem bromwichHalfPlane_oneSidedLaplace_eq {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ 2 g) (hcausal : ∀ t : ℝ, t ≤ 0 → g t = 0)
    (hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖iteratedDeriv 2 g t‖) (Ioi 0))
    (t : ℝ) :
    bromwichHalfPlane σ (oneSidedLaplace g) t = g t := by
  have h0 : ∀ j < 2, iteratedDeriv j g 0 = 0 :=
    fun j hj ↦ iteratedDeriv_zero_of_causal hg hcausal hj.le
  have hint0 := (integrableOn_and_oneSidedLaplace_eq_of_iteratedDeriv_zero hσ hg h0 hint2).1
  let gσ : ℝ → ℂ := fun u ↦ (Real.exp (-σ * u) : ℂ) * g u
  have hgσ_cont : Continuous gσ :=
    (Complex.continuous_ofReal.comp (by fun_prop)).mul hg.continuous
  have hgσ_int : Integrable gσ volume := by
    have hind : gσ = indicator (Ioi 0) gσ := by
      ext u
      by_cases hu : 0 < u
      · rw [indicator_of_mem (Set.mem_Ioi.mpr hu)]
      · rw [indicator_of_notMem (Set.mem_Ioi.not.mpr hu)]
        simp [gσ, hcausal u (not_lt.mp hu)]
    rw [hind, integrable_indicator_iff measurableSet_Ioi]
    exact hint0.mono' hgσ_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
  have hfour_eq : ∀ ξ : ℝ, (𝓕 gσ) ξ =
      oneSidedLaplace g ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, oneSidedLaplace_def,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [gσ, smul_eq_mul]
      rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    · intro u hu; simp [gσ, hcausal u (not_lt.mp hu)]
  let C₂ : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-σ * u) * ‖iteratedDeriv 2 g u‖
  have hfour_int : Integrable (𝓕 gσ) volume := by
    have hcont_f : Continuous (𝓕 gσ) := by
      rw [funext hfour_eq]
      exact (continuousOn_oneSidedLaplace hg.continuous.aestronglyMeasurable hint0).comp_continuous
        (by fun_prop) fun _ ↦ by simp
    refine ((integrable_inv_one_add_mul_sq (div_ne_zero Real.two_pi_pos.ne' hσ.ne')).const_mul
      (C₂ / σ ^ 2)).mono' hcont_f.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [hfour_eq ξ]
    set z : ℂ := (σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have hnorm_sq : ‖z‖ ^ 2 = σ ^ 2 * (1 + (2 * Real.pi / σ * ξ) ^ 2) := by
      have h1 : ‖z‖ ^ 2 = σ ^ 2 + (2 * Real.pi * ξ) ^ 2 := by
        simpa [z, sq, Complex.normSq_apply] using (Complex.normSq_eq_norm_sq z).symm
      rw [h1]; field_simp [hσ.ne']
    calc ‖oneSidedLaplace g z‖
        ≤ ‖z‖⁻¹ ^ 2 * C₂ :=
          norm_oneSidedLaplace_le_of_iteratedDeriv_zero hσ hg h0 hint2 (by simp [z])
      _ = (C₂ / σ ^ 2) * (1 + (2 * Real.pi / σ * ξ) ^ 2)⁻¹ := by
          rw [inv_pow, ← div_eq_inv_mul, hnorm_sq]; field_simp [hσ.ne']
  have hrec := congrFun (hgσ_cont.fourierInv_fourier_eq hgσ_int hfour_int) t
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hrec
  have hcomp : (fun ξ : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * ξ * (-t)) * Complex.I) • (𝓕 gσ) ξ) =
      fun ξ : ℝ ↦ (fun y : ℝ ↦ Complex.exp (↑(y * t) * Complex.I) *
        oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)) (2 * Real.pi * ξ) := by
    ext ξ; rw [hfour_eq ξ]; simp only [smul_eq_mul]; congr 2; push_cast; ring
  rw [hcomp, Measure.integral_comp_mul_left
      (fun y : ℝ ↦ Complex.exp (↑(y * t) * Complex.I) *
        oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)) (2 * Real.pi),
    abs_of_pos (inv_pos.mpr Real.two_pi_pos), Complex.real_smul] at hrec
  have hfactor : (∫ y : ℝ, Complex.exp (↑(y * t) * Complex.I) *
        oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      (Real.exp (-σ * t) : ℂ) * ∫ y : ℝ,
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
          oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfactor] at hrec
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-σ * t)))
  rw [bromwichHalfPlane_def, verticalLineIntegral_def]
  calc (Real.exp (-σ * t) : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
            oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I))
      = ↑(2 * Real.pi)⁻¹ * ((Real.exp (-σ * t) : ℂ) * ∫ y : ℝ,
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
            oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)) := by push_cast; ring
    _ = gσ t := hrec
    _ = (Real.exp (-σ * t) : ℂ) * g t := rfl

/-! ### Power-Decay ($\nu < -1$) Bromwich Calculus and `operationalConv` -/

private lemma norm_vertical_rpow_eq {σ : ℝ} (hσ : 0 < σ) (ν y : ℝ) :
    ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ ν = σ ^ ν * ((1 : ℝ) + ‖σ⁻¹ * y‖ ^ 2) ^ (ν / 2) := by
  have hsq : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 * (1 + ‖σ⁻¹ * y‖ ^ 2) := by
    have h1 : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + y ^ 2 := by
      simpa [sq, Complex.normSq_apply] using
        (Complex.normSq_eq_norm_sq ((σ : ℂ) + (y : ℂ) * Complex.I)).symm
    rw [h1, Real.norm_eq_abs, sq_abs]; field_simp [hσ.ne']
  have hnorm : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ =
      (σ ^ 2 * (1 + ‖σ⁻¹ * y‖ ^ 2)) ^ ((1 : ℝ) / 2) := by
    rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm, ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
  ring_nf

private lemma integrable_vertical_rpow {σ : ℝ} (hσ : 0 < σ) {ν : ℝ} (hν : ν < -1) :
    Integrable (fun y : ℝ ↦ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ ν) volume := by
  have hbase : Integrable (fun u : ℝ ↦ ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(-ν) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) (by simp; linarith)
  have hcomp : Integrable (fun y : ℝ ↦ σ ^ ν * ((1 : ℝ) + ‖σ⁻¹ * y‖ ^ 2) ^ (ν / 2)) volume := by
    simpa [neg_neg] using (hbase.comp_mul_left' (inv_ne_zero hσ.ne')).const_mul (σ ^ ν)
  exact hcomp.congr (Eventually.of_forall fun y ↦ (norm_vertical_rpow_eq hσ ν y).symm)

private lemma nonneg_const_of_rpow_bound {σ C ν : ℝ} (hσ : 0 < σ) {F : ℂ → ℂ}
    (hb : ∀ s : ℂ, σ ≤ s.re → ‖F s‖ ≤ C * ‖s‖ ^ ν) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb (σ : ℂ) (by simp)))
    (Real.rpow_pos_of_pos (by simpa [abs_of_pos hσ] using hσ) ν)

private lemma verticalIntegrable_cexp_of_rpow_bound {σ C ν : ℝ} (hσ : 0 < σ) (hν : ν < -1)
    {F : ℂ → ℂ} (hcont : ContinuousOn F {s : ℂ | σ ≤ s.re})
    (hb : ∀ s : ℂ, σ ≤ s.re → ‖F s‖ ≤ C * ‖s‖ ^ ν) (t : ℝ) :
    Complex.VerticalIntegrable (fun s : ℂ ↦ Complex.exp (s * t) * F s) σ := by
  have hmeas : Continuous (fun y : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) * F ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
    (by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)).mul
      (hcont.comp_continuous (by fun_prop) fun _ ↦ by simp)
  refine ((integrable_vertical_rpow hσ hν).const_mul (Real.exp (σ * t) * C)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _ (by simp)) (Real.exp_pos _).le

/-- **Bromwich properties under power decay $\nu < -1$**: if $F$ is continuous on
$\{\mathrm{Re}(s) \ge \sigma\}$ ($\sigma > 0$), holomorphic on $\{\mathrm{Re}(s) > \sigma\}$, and
satisfies $\|F(s)\| \le C \|s\|^\nu$ on $\{\mathrm{Re}(s) \ge \sigma\}$ with $\nu < -1$, then
`bromwichHalfPlane σ F` is continuous on $\mathbb{R}$, invariant under shifting $\sigma$ to the
right, and zero on $(-\infty, 0]$. -/
theorem bromwichHalfPlane_props_of_rpow_decay {σ C ν : ℝ} (hσ : 0 < σ) (hν : ν < -1)
    {F : ℂ → ℂ} (hcont : ContinuousOn F {s : ℂ | σ ≤ s.re})
    (hdiff : DifferentiableOn ℂ F {s : ℂ | σ < s.re})
    (hb : ∀ s : ℂ, σ ≤ s.re → ‖F s‖ ≤ C * ‖s‖ ^ ν) :
    Continuous (bromwichHalfPlane σ F) ∧
      (∀ {σ₁ σ₂ : ℝ}, σ ≤ σ₁ → σ₁ ≤ σ₂ → ∀ t : ℝ,
        bromwichHalfPlane σ₁ F t = bromwichHalfPlane σ₂ F t) ∧
      (∀ {t : ℝ}, t ≤ 0 → bromwichHalfPlane σ F t = 0) := by
  have hC : 0 ≤ C := nonneg_const_of_rpow_bound hσ hb
  have hcont_t : Continuous (bromwichHalfPlane σ F) := by
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    have hca : ContinuousAt (fun t : ℝ ↦ ∫ y : ℝ,
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
          F ((σ : ℂ) + (y : ℂ) * Complex.I)) t₀ := by
      refine continuousAt_of_dominated
        (bound := fun y : ℝ ↦ (Real.exp (σ * (|t₀| + 1)) * C) *
          ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ ν)
        (Eventually.of_forall fun t ↦
          (verticalIntegrable_cexp_of_rpow_bound hσ hν hcont hb t).aestronglyMeasurable)
        ?_ ((integrable_vertical_rpow hσ hν).const_mul _)
        (Eventually.of_forall fun _ ↦ by fun_prop)
      filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
      refine Eventually.of_forall fun y ↦ ?_
      have htb : t ≤ |t₀| + 1 := by
        have hd : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
        linarith [le_abs_self t, abs_sub_abs_le_abs_sub t t₀]
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htb hσ.le))
        (hb _ (by simp)) (norm_nonneg _) (Real.exp_pos _).le
    exact (show bromwichHalfPlane σ F = fun t : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
          F ((σ : ℂ) + (y : ℂ) * Complex.I) from rfl) ▸ hca.const_mul _
  have hshift : ∀ {σ₁ σ₂ : ℝ}, σ ≤ σ₁ → σ₁ ≤ σ₂ → ∀ t : ℝ,
      bromwichHalfPlane σ₁ F t = bromwichHalfPlane σ₂ F t := by
    intro σ₁ σ₂ hσ₁ hle t
    rcases hle.eq_or_lt with rfl | hlt
    · rfl
    have hσ₁_pos : 0 < σ₁ := hσ.trans_le hσ₁
    let g : ℂ → ℂ := fun z ↦ Complex.exp (z * t) * F z
    have ht1 := MeasureTheory.intervalIntegral_tendsto_integral
      (verticalIntegrable_cexp_of_rpow_bound hσ₁_pos hν
        (hcont.mono fun _ hz ↦ hσ₁.trans hz) (fun z hz ↦ hb z (hσ₁.trans hz)) t)
      tendsto_neg_atTop_atBot tendsto_id
    have ht2 := MeasureTheory.intervalIntegral_tendsto_integral
      (verticalIntegrable_cexp_of_rpow_bound (hσ₁_pos.trans hlt) hν
        (hcont.mono fun _ hz ↦ (hσ₁.trans hle).trans hz)
        (fun z hz ↦ hb z ((hσ₁.trans hle).trans hz)) t)
      tendsto_neg_atTop_atBot tendsto_id
    let M : ℝ := max (Real.exp (σ₁ * t)) (Real.exp (σ₂ * t))
    have hM : 0 ≤ M := (Real.exp_pos _).le.trans (le_max_left _ _)
    have htend0 : Tendsto (fun R : ℝ ↦ 2 * (M * C * (σ₂ - σ₁)) * R ^ ν) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -ν)).const_mul
        (2 * (M * C * (σ₂ - σ₁)))
    have hdiff_tend : Tendsto (fun R : ℝ ↦
        (∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [sub_zero]
      let z : ℂ := (σ₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
      let w : ℂ := (σ₂ : ℂ) + (R : ℂ) * Complex.I
      have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
        g z w
        (((Continuous.continuousOn (by fun_prop)).mul hcont).mono fun ζ hζ ↦ by
          have hm : ζ.re ∈ uIcc σ₁ σ₂ := by simpa [z, w] using hζ.1
          rw [uIcc_of_le hle] at hm; exact hσ₁.trans hm.1)
        ((((differentiable_id.mul_const (t : ℂ)).cexp.differentiableOn).mul hdiff).mono
          fun ζ hζ ↦ by
            have hm : ζ.re ∈ Ioo (min σ₁ σ₂) (max σ₁ σ₂) := by simpa [z, w] using hζ.1
            rw [min_eq_left hle, max_eq_right hle] at hm; exact hσ₁.trans_lt hm.1)
      simp only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hrect
      have hid_eq : Complex.I *
          ((∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
            ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) =
          (∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * Complex.I)) -
            ∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) := by
        linear_combination hrect
      have hhoriz : ∀ s : ℝ, |s| = R →
          ‖∫ x in σ₁..σ₂, g ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤
            (M * C * (σ₂ - σ₁)) * R ^ ν := fun s hs ↦ by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := σ₂)
          (C := (M * C) * R ^ ν) fun x hx ↦ ?_).trans_eq
          (by rw [abs_of_pos (sub_pos.mpr hlt)]; ring)
        rw [uIoc_of_le hle] at hx
        set ζ : ℂ := (x : ℂ) + (s : ℂ) * Complex.I
        have hexp_le : ‖Complex.exp (ζ * t)‖ ≤ M := by
          rw [Complex.norm_exp, Complex.re_mul_ofReal]
          simp only [ζ, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          rcases le_or_gt 0 t with ht0 | ht0
          · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.2 ht0)).trans
              (le_max_right _ _)
          · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hx.1.le ht0.le)).trans
              (le_max_left _ _)
        have hF_le : ‖F ζ‖ ≤ C * R ^ ν :=
          (hb ζ (by simpa [ζ] using hσ₁.trans hx.1.le)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hR (by rw [← hs]; simpa [ζ] using Complex.abs_im_le_norm ζ)
              (by linarith)) hC)
        change ‖Complex.exp (ζ * t) * F ζ‖ ≤ _
        rw [norm_mul, mul_assoc]
        exact mul_le_mul hexp_le hF_le (norm_nonneg _) hM
      rw [← one_mul ‖_ - _‖, ← Complex.norm_I, ← norm_mul, hid_eq]
      calc _ ≤ ‖∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * Complex.I)‖ +
              ‖∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ ≤ (M * C * (σ₂ - σ₁)) * R ^ ν + (M * C * (σ₂ - σ₁)) * R ^ ν :=
            add_le_add (hhoriz R (abs_of_pos hR)) (hhoriz (-R) (by rw [abs_neg, abs_of_pos hR]))
        _ = 2 * (M * C * (σ₂ - σ₁)) * R ^ ν := by ring
    have heq_int : ∫ y : ℝ, Complex.exp (((σ₂ : ℂ) + (y : ℂ) * Complex.I) * t) *
          F ((σ₂ : ℂ) + (y : ℂ) * Complex.I) =
        ∫ y : ℝ, Complex.exp (((σ₁ : ℂ) + (y : ℂ) * Complex.I) * t) *
          F ((σ₁ : ℂ) + (y : ℂ) * Complex.I) :=
      sub_eq_zero.mp (tendsto_nhds_unique (ht2.sub ht1) hdiff_tend)
    simp only [bromwichHalfPlane_def, verticalLineIntegral_def]
    rw [heq_int]
  refine ⟨hcont_t, hshift, fun {t} ht ↦ ?_⟩
  suffices hzero : ‖bromwichHalfPlane σ F t‖ ≤ 0 from norm_le_zero_iff.mp hzero
  let Iν : ℝ := ∫ u : ℝ, ((1 : ℝ) + ‖u‖ ^ 2) ^ (ν / 2)
  have htend : Tendsto (fun S : ℝ ↦ (2 * Real.pi)⁻¹ * (C * Iν) * S ^ (ν + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(ν + 1))).const_mul
      ((2 * Real.pi)⁻¹ * (C * Iν))
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop σ] with S hS
  have hS_pos : 0 < S := hσ.trans_le hS
  rw [hshift le_rfl hS t, bromwichHalfPlane_def, verticalLineIntegral_def, norm_mul]
  have hpi : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hpi]
  have hint_le : ‖∫ y : ℝ, Complex.exp (((S : ℂ) + (y : ℂ) * Complex.I) * t) *
        F ((S : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (C * Iν) * S ^ (ν + 1) := by
    calc ‖∫ y : ℝ, Complex.exp (((S : ℂ) + (y : ℂ) * Complex.I) * t) *
            F ((S : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ∫ y : ℝ, C * ‖(S : ℂ) + (y : ℂ) * Complex.I‖ ^ ν := by
          refine norm_integral_le_of_norm_le ((integrable_vertical_rpow hS_pos hν).const_mul C)
            (Eventually.of_forall fun y ↦ ?_)
          have hexp1 : ‖Complex.exp (((S : ℂ) + (y : ℂ) * Complex.I) * t)‖ ≤ 1 := by
            rw [Complex.norm_exp, Complex.re_mul_ofReal]
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero]
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hS_pos.le ht)
          rw [norm_mul]
          exact (mul_le_mul hexp1 (hb _ (by simpa using hS)) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
      _ = C * (S ^ ν * ∫ y : ℝ, ((1 : ℝ) + ‖S⁻¹ * y‖ ^ 2) ^ (ν / 2)) := by
          simp_rw [norm_vertical_rpow_eq hS_pos ν]; rw [integral_const_mul, integral_const_mul]
      _ = C * (S ^ ν * (S * Iν)) := by
          rw [Measure.integral_comp_mul_left (fun u : ℝ ↦ ((1 : ℝ) + ‖u‖ ^ 2) ^ (ν / 2)) S⁻¹,
            inv_inv, abs_of_pos hS_pos, smul_eq_mul]
      _ = (C * Iν) * S ^ (ν + 1) := by rw [Real.rpow_add_one hS_pos.ne']; ring
  calc (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, Complex.exp (((S : ℂ) + (y : ℂ) * Complex.I) * t) *
          F ((S : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ((C * Iν) * S ^ (ν + 1)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (2 * Real.pi)⁻¹ * (C * Iν) * S ^ (ν + 1) := by ring

/-- Distributional/operational convolution $K(\partial_t) g(t) = \mathcal{L}^{-1}\{K G\}(t)$
defined via the Bromwich contour integral along $\mathrm{Re}(s) = \sigma$. -/
@[expose] def operationalConv (σ : ℝ) (K G : ℂ → ℂ) (t : ℝ) : ℂ :=
  bromwichHalfPlane σ (fun s ↦ K s * G s) t

/-- Definitional unfolding of `operationalConv`. -/
lemma operationalConv_def (σ : ℝ) (K G : ℂ → ℂ) (t : ℝ) :
    operationalConv σ K G t = bromwichHalfPlane σ (fun s ↦ K s * G s) t := rfl

/-- **Continuity, contour-shift invariance, and causal vanishing of `operationalConv`**: if
$\|K(s)\| \le C_K \|s\|^\mu$ and $\|G(s)\| \le C_G \|s\|^{-\mu - 1 - \varepsilon}$
($\varepsilon > 0$) on $\{\mathrm{Re}(s) \ge \sigma\}$ ($\sigma > 0$), then `operationalConv σ K G`
is continuous on $\mathbb{R}$, invariant under shifting $\sigma$ to any $\sigma' \ge \sigma$, and
zero for $t \le 0$. -/
theorem continuous_and_causal_operationalConv_of_rpow_decay {σ CK CG μ ε : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) {K G : ℂ → ℂ}
    (hK_cont : ContinuousOn K {s : ℂ | σ ≤ s.re})
    (hK_diff : DifferentiableOn ℂ K {s : ℂ | σ < s.re})
    (hG_cont : ContinuousOn G {s : ℂ | σ ≤ s.re})
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | σ < s.re})
    (hK_b : ∀ s : ℂ, σ ≤ s.re → ‖K s‖ ≤ CK * ‖s‖ ^ μ)
    (hG_b : ∀ s : ℂ, σ ≤ s.re → ‖G s‖ ≤ CG * ‖s‖ ^ (-μ - 1 - ε)) :
    Continuous (operationalConv σ K G) ∧
      (∀ σ' : ℝ, σ ≤ σ' → ∀ t : ℝ, operationalConv σ K G t = operationalConv σ' K G t) ∧
      (∀ t : ℝ, t ≤ 0 → operationalConv σ K G t = 0) := by
  have hCK : 0 ≤ CK := nonneg_const_of_rpow_bound hσ hK_b
  have hprod_b : ∀ s : ℂ, σ ≤ s.re → ‖K s * G s‖ ≤ (CK * CG) * ‖s‖ ^ (-1 - ε) := fun s hs ↦ by
    have hs_pos : 0 < ‖s‖ :=
      (hσ.trans_le hs).trans_le ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
    calc ‖K s * G s‖ = ‖K s‖ * ‖G s‖ := norm_mul _ _
      _ ≤ (CK * ‖s‖ ^ μ) * (CG * ‖s‖ ^ (-μ - 1 - ε)) :=
          mul_le_mul (hK_b s hs) (hG_b s hs) (norm_nonneg _) (by positivity)
      _ = (CK * CG) * (‖s‖ ^ μ * ‖s‖ ^ (-μ - 1 - ε)) := by ring
      _ = (CK * CG) * ‖s‖ ^ (-1 - ε) := by rw [← Real.rpow_add hs_pos]; congr 2; ring
  obtain ⟨hc, hsh, hz⟩ := bromwichHalfPlane_props_of_rpow_decay hσ (by linarith : -1 - ε < -1)
    (hK_cont.mul hG_cont) (hK_diff.mul hG_diff) hprod_b
  exact ⟨hc, fun _ hσ' t ↦ hsh le_rfl hσ' t, fun _ ht ↦ hz ht⟩

/-- **Continuity and causal vanishing for smooth vanishing-at-zero data ($m > \mu + 1$)**:
if $\|K(s)\| \le C_K \|s\|^\mu$ on $\{\mathrm{Re}(s) \ge \sigma\}$ ($\sigma > 0$) and
$g \in C^m(\mathbb{R})$ has $g^{(j)}(0) = 0$ ($j < m$) with $m > \mu + 1$, then
$K(\partial_t) g$ is continuous on $\mathbb{R}$ and vanishes on $(-\infty, 0]$ (in particular
$K(\partial_t) g(0) = 0$). -/
theorem continuous_and_zero_operationalConv_of_smooth_causal {σ CK μ : ℝ} (hσ : 0 < σ)
    {m : ℕ} (hm : μ + 1 < (m : ℝ)) {K : ℂ → ℂ} {g : ℝ → ℂ}
    (hK_cont : ContinuousOn K {s : ℂ | σ ≤ s.re})
    (hK_diff : DifferentiableOn ℂ K {s : ℂ | σ < s.re})
    (hK_b : ∀ s : ℂ, σ ≤ s.re → ‖K s‖ ≤ CK * ‖s‖ ^ μ)
    (hg : ContDiff ℝ m g) (h0 : ∀ j < m, iteratedDeriv j g 0 = 0)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖iteratedDeriv m g t‖) (Ioi 0)) :
    Continuous (operationalConv σ K (oneSidedLaplace g)) ∧
      (∀ t : ℝ, t ≤ 0 → operationalConv σ K (oneSidedLaplace g) t = 0) ∧
      operationalConv σ K (oneSidedLaplace g) 0 = 0 := by
  have hint_g := (integrableOn_and_oneSidedLaplace_eq_of_iteratedDeriv_zero hσ hg h0 hint).1
  let CG : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * ‖iteratedDeriv m g t‖
  have hG_b : ∀ s : ℂ, σ ≤ s.re →
      ‖oneSidedLaplace g s‖ ≤ CG * ‖s‖ ^ (-μ - 1 - ((m : ℝ) - μ - 1)) := fun s hs ↦ by
    have hs_pos : 0 < ‖s‖ :=
      (hσ.trans_le hs).trans_le ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
    have hpow : ‖s‖⁻¹ ^ m = ‖s‖ ^ (-μ - 1 - ((m : ℝ) - μ - 1)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hs_pos.le]; congr 1; ring
    simpa [CG, hpow, mul_comm] using
      norm_oneSidedLaplace_le_of_iteratedDeriv_zero hσ hg h0 hint hs
  obtain ⟨hc, -, hz⟩ := continuous_and_causal_operationalConv_of_rpow_decay hσ
    (by linarith : 0 < (m : ℝ) - μ - 1) hK_cont hK_diff
    (continuousOn_oneSidedLaplace hg.continuous.aestronglyMeasurable hint_g)
    (differentiableOn_oneSidedLaplace hg.continuous.aestronglyMeasurable hint_g)
    hK_b hG_b
  exact ⟨hc, hz, hz 0 le_rfl⟩

/-! ### Section 2: BDF2 and Trapezoidal Generating Functions, Order-2 Accuracy, and A-Stability -/

/-- Generating function of the second-order backward differentiation formula (BDF2):
$\delta_{\mathrm{BDF2}}(\zeta) = (1 - \zeta) + \frac{1}{2}(1 - \zeta)^2$. -/
@[expose] def bdf2Symbol (ζ : ℂ) : ℂ :=
  (1 - ζ) + (1 / 2 : ℂ) * (1 - ζ) ^ 2

/-- Definitional unfolding of `bdf2Symbol`. -/
lemma bdf2Symbol_def (ζ : ℂ) : bdf2Symbol ζ = (1 - ζ) + (1 / 2 : ℂ) * (1 - ζ) ^ 2 := rfl

/-- Evaluation of `bdf2Symbol` at $\zeta = 0$. -/
@[simp, grind =]
lemma bdf2Symbol_zero : bdf2Symbol 0 = 3 / 2 := by rw [bdf2Symbol_def]; norm_num

/-- Evaluation of `bdf2Symbol` at $\zeta = 1$. -/
@[simp, grind =]
lemma bdf2Symbol_one : bdf2Symbol 1 = 0 := by rw [bdf2Symbol_def]; norm_num

/-- Generating function of the second-order trapezoidal rule:
$\delta_{\mathrm{trap}}(\zeta) = 2 \frac{1 - \zeta}{1 + \zeta}$. -/
@[expose] def trapezoidalSymbol (ζ : ℂ) : ℂ :=
  2 * (1 - ζ) / (1 + ζ)

/-- Definitional unfolding of `trapezoidalSymbol`. -/
lemma trapezoidalSymbol_def (ζ : ℂ) : trapezoidalSymbol ζ = 2 * (1 - ζ) / (1 + ζ) := rfl

/-- Evaluation of `trapezoidalSymbol` at $\zeta = 0$. -/
@[simp, grind =]
lemma trapezoidalSymbol_zero : trapezoidalSymbol 0 = 2 := by rw [trapezoidalSymbol_def]; norm_num

/-- Evaluation of `trapezoidalSymbol` at $\zeta = 1$. -/
@[simp, grind =]
lemma trapezoidalSymbol_one : trapezoidalSymbol 1 = 0 := by rw [trapezoidalSymbol_def]; norm_num

/-- Discrete operational symbol $s^{\Delta t} = \frac{\delta(e^{-s \Delta t})}{\Delta t}$. -/
@[expose] def cqDiscreteSymbol (δ : ℂ → ℂ) (dt : ℝ) (s : ℂ) : ℂ :=
  δ (Complex.exp (-s * dt)) / dt

/-- Definitional unfolding of `cqDiscreteSymbol`. -/
lemma cqDiscreteSymbol_def (δ : ℂ → ℂ) (dt : ℝ) (s : ℂ) :
    cqDiscreteSymbol δ dt s = δ (Complex.exp (-s * dt)) / dt := rfl

/-- Exact real-part identity for `bdf2Symbol`:
$\mathrm{Re}\,\delta_{\mathrm{BDF2}}(\zeta) =
(1 - \mathrm{Re}\,\zeta)^2 + \frac{1}{2}(1 - \|\zeta\|^2)$. -/
theorem re_bdf2Symbol_eq (ζ : ℂ) :
    (bdf2Symbol ζ).re = (1 - ζ.re) ^ 2 + (1 / 2) * (1 - ‖ζ‖ ^ 2) := by
  have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    simpa [sq, Complex.normSq_apply] using (Complex.normSq_eq_norm_sq ζ).symm
  have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 ∧ ((1 / 2 : ℂ)).im = 0 := by constructor <;> norm_num
  rw [bdf2Symbol_def, hsq]
  simp only [sq, add_re, sub_re, one_re, mul_re, hhalf.1, hhalf.2, sub_im, one_im, zero_sub,
    mul_im, neg_mul, mul_neg, neg_neg]
  ring

/-- Open-unit-disk A-stability of `bdf2Symbol`: $\mathrm{Re}\,\delta_{\mathrm{BDF2}}(\zeta) > 0$
for $\|\zeta\| < 1$. -/
theorem re_bdf2Symbol_pos_of_norm_lt_one {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    0 < (bdf2Symbol ζ).re := by
  rw [re_bdf2Symbol_eq]
  nlinarith [norm_nonneg ζ, sq_nonneg (1 - ζ.re)]

/-- Right-half-plane A-stability of `bdf2Symbol`: $\mathrm{Re}\,\delta_{\mathrm{BDF2}}(e^{-z}) > 0$
for $\mathrm{Re}(z) > 0$. -/
theorem re_bdf2Symbol_exp_neg_pos {z : ℂ} (hz : 0 < z.re) :
    0 < (bdf2Symbol (Complex.exp (-z))).re :=
  re_bdf2Symbol_pos_of_norm_lt_one (by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith)

/-- If $\|\zeta\| < 1$, then $1 + \zeta \ne 0$. -/
lemma one_add_ne_zero_of_norm_lt_one {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 1 + ζ ≠ 0 := fun h ↦ by
  have h1 : ζ = -1 := eq_neg_of_add_eq_zero_right h
  simp [h1] at hζ

/-- Exact real-part identity for `trapezoidalSymbol`:
$\mathrm{Re}\,\delta_{\mathrm{trap}}(\zeta) = \frac{2(1 - \|\zeta\|^2)}{\|1 + \zeta\|^2}$. -/
theorem re_trapezoidalSymbol_eq (ζ : ℂ) :
    (trapezoidalSymbol ζ).re = 2 * (1 - ‖ζ‖ ^ 2) / ‖1 + ζ‖ ^ 2 := by
  have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    simpa [sq, Complex.normSq_apply] using (Complex.normSq_eq_norm_sq ζ).symm
  rw [trapezoidalSymbol_def, Complex.div_re, Complex.normSq_eq_norm_sq (1 + ζ), hsq, ← add_div]
  congr 1
  simp only [mul_re, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, zero_sub, zero_mul,
    add_re, mul_im, mul_neg, zero_add, add_im]
  ring

/-- Open-unit-disk A-stability of `trapezoidalSymbol`:
$\mathrm{Re}\,\delta_{\mathrm{trap}}(\zeta) > 0$ for $\|\zeta\| < 1$. -/
theorem re_trapezoidalSymbol_pos_of_norm_lt_one {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    0 < (trapezoidalSymbol ζ).re := by
  rw [re_trapezoidalSymbol_eq]
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have h2 : 0 < ‖1 + ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (one_add_ne_zero_of_norm_lt_one hζ))
  positivity

/-- Right-half-plane A-stability of `trapezoidalSymbol`:
$\mathrm{Re}\,\delta_{\mathrm{trap}}(e^{-z}) > 0$ for $\mathrm{Re}(z) > 0$. -/
theorem re_trapezoidalSymbol_exp_neg_pos {z : ℂ} (hz : 0 < z.re) :
    0 < (trapezoidalSymbol (Complex.exp (-z))).re :=
  re_trapezoidalSymbol_pos_of_norm_lt_one (by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith)

/-- `bdf2Symbol` is complex differentiable everywhere. -/
theorem differentiable_bdf2Symbol : Differentiable ℂ bdf2Symbol := fun _ ↦ by
  unfold bdf2Symbol; fun_prop

/-- `trapezoidalSymbol` is complex differentiable on `Metric.ball 0 1`. -/
theorem differentiableOn_trapezoidalSymbol :
    DifferentiableOn ℂ trapezoidalSymbol (Metric.ball 0 1) := fun ζ hζ ↦ by
  unfold trapezoidalSymbol
  exact DifferentiableWithinAt.div (by fun_prop) (by fun_prop)
    (one_add_ne_zero_of_norm_lt_one (by simpa [Metric.mem_ball] using hζ))

private lemma norm_exp_neg_sub_quad_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp (-z) - (1 - z + z ^ 2 / 2)‖ ≤ (2 / 9 : ℝ) * ‖z‖ ^ 3 := by
  have hb := Complex.exp_bound (x := -z) (by simpa using hz) (n := 3) (by decide)
  have hsum : (∑ m ∈ Finset.range 3, (-z) ^ m / (m.factorial : ℂ)) = 1 - z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum, norm_neg] at hb
  exact hb.trans_eq (by norm_num [Nat.factorial]; ring)

/-- Quantitative second-order consistency of `bdf2Symbol`: for $\|z\| \le 1$,
$\|\delta_{\mathrm{BDF2}}(e^{-z}) - z\| \le 2 \|z\|^3$. -/
theorem norm_bdf2Symbol_exp_neg_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖bdf2Symbol (Complex.exp (-z)) - z‖ ≤ 2 * ‖z‖ ^ 3 := by
  set R : ℂ := Complex.exp (-z) - (1 - z + z ^ 2 / 2)
  have hR : ‖R‖ ≤ (2 / 9 : ℝ) * ‖z‖ ^ 3 := norm_exp_neg_sub_quad_le hz
  have hR1 : ‖R‖ ≤ 1 := hR.trans (by
    have hz3 : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    linarith)
  have hid : bdf2Symbol (Complex.exp (-z)) - z =
      -z ^ 3 / 2 + z ^ 4 / 8 - R * (1 + z - z ^ 2 / 2) + (1 / 2 : ℂ) * R ^ 2 := by
    have hexp : Complex.exp (-z) = 1 - z + z ^ 2 / 2 + R := by simp [R]
    rw [bdf2Symbol_def, hexp]; ring
  have hz3_le : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  have h1z : ‖1 + z - z ^ 2 / 2‖ ≤ 5 / 2 := by
    have hsq : ‖z ^ 2 / 2‖ ≤ 1 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      have hz2_le : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      linarith
    calc ‖1 + z - z ^ 2 / 2‖ ≤ ‖(1 : ℂ) + z‖ + ‖z ^ 2 / 2‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖z‖) + 1 / 2 := add_le_add (norm_add_le _ _) hsq
      _ ≤ 5 / 2 := by simp only [norm_one]; linarith
  have hz4 : ‖z ^ 4 / 8‖ ≤ (1 / 8 : ℝ) * ‖z‖ ^ 3 := by
    rw [norm_div, norm_pow, Complex.norm_ofNat, pow_succ]
    linarith [mul_le_mul_of_nonneg_left hz (pow_nonneg (norm_nonneg z) 3)]
  have hz3 : ‖-z ^ 3 / 2‖ = (1 / 2 : ℝ) * ‖z‖ ^ 3 := by
    rw [norm_div, norm_neg, norm_pow, Complex.norm_ofNat]; ring
  have hR_prod : ‖R * (1 + z - z ^ 2 / 2)‖ ≤ (5 / 9 : ℝ) * ‖z‖ ^ 3 := by
    rw [norm_mul]
    exact (mul_le_mul hR h1z (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hR_sq : ‖(1 / 2 : ℂ) * R ^ 2‖ ≤ (1 / 9 : ℝ) * ‖z‖ ^ 3 := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_pow, sq]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hR hR1 (norm_nonneg _) (by positivity)) (by norm_num)).trans_eq (by ring)
  have hz_nn : 0 ≤ ‖z‖ ^ 3 := by positivity
  rw [hid]
  linarith [norm_add_le (-z ^ 3 / 2 + z ^ 4 / 8 - R * (1 + z - z ^ 2 / 2)) ((1 / 2 : ℂ) * R ^ 2),
    norm_sub_le (-z ^ 3 / 2 + z ^ 4 / 8) (R * (1 + z - z ^ 2 / 2)),
    norm_add_le (-z ^ 3 / 2) (z ^ 4 / 8)]

/-- Asymptotic second-order consistency of `bdf2Symbol`:
$\delta_{\mathrm{BDF2}}(e^{-z}) - z = \mathcal{O}(z^3)$ as $z \to 0$. -/
theorem isBigO_bdf2Symbol_exp_neg_sub :
    (fun z : ℂ ↦ bdf2Symbol (Complex.exp (-z)) - z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 3) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [norm_pow]
  exact norm_bdf2Symbol_exp_neg_sub_le
    (by have h := Metric.mem_ball.mp hz; rw [dist_zero_right] at h; linarith)

/-- Quantitative second-order consistency of `trapezoidalSymbol`: for $\|z\| \le \frac{1}{2}$,
$\|\delta_{\mathrm{trap}}(e^{-z}) - z\| \le 2 \|z\|^3$. -/
theorem norm_trapezoidalSymbol_exp_neg_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖trapezoidalSymbol (Complex.exp (-z)) - z‖ ≤ 2 * ‖z‖ ^ 3 := by
  have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have hexp_sub : ‖Complex.exp (-z) - 1‖ ≤ 1 := by
    calc ‖Complex.exp (-z) - 1‖ ≤ 2 * ‖-z‖ := Complex.norm_exp_sub_one_le (by simpa using hz1)
      _ ≤ 1 := by rw [norm_neg]; linarith
  have hden_ge : 1 ≤ ‖(1 : ℂ) + Complex.exp (-z)‖ := by
    have htri : ‖(2 : ℂ)‖ ≤ ‖1 - Complex.exp (-z)‖ + ‖1 + Complex.exp (-z)‖ := by
      conv_lhs => rw [show (2 : ℂ) = (1 - Complex.exp (-z)) + (1 + Complex.exp (-z)) by ring]
      exact norm_add_le _ _
    rw [Complex.norm_ofNat, norm_sub_rev] at htri; linarith
  have hden_ne : (1 : ℂ) + Complex.exp (-z) ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le hden_ge)
  set R : ℂ := Complex.exp (-z) - (1 - z + z ^ 2 / 2)
  have hR : ‖R‖ ≤ (2 / 9 : ℝ) * ‖z‖ ^ 3 := norm_exp_neg_sub_quad_le hz1
  have hid : trapezoidalSymbol (Complex.exp (-z)) - z =
      (-(2 + z) * R - z ^ 3 / 2) / (1 + Complex.exp (-z)) := by
    have hexp : Complex.exp (-z) = 1 - z + z ^ 2 / 2 + R := by simp [R]
    rw [trapezoidalSymbol_def]; field_simp [hden_ne]; rw [hexp]; ring
  have h2z : ‖-(2 + z)‖ ≤ 5 / 2 := by
    rw [norm_neg]
    calc ‖(2 : ℂ) + z‖ ≤ ‖(2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 5 / 2 := by rw [Complex.norm_ofNat]; linarith
  have hnum : ‖-(2 + z) * R - z ^ 3 / 2‖ ≤ 2 * ‖z‖ ^ 3 := by
    have h1 : ‖-(2 + z) * R‖ ≤ (5 / 9 : ℝ) * ‖z‖ ^ 3 := by
      rw [norm_mul]
      exact (mul_le_mul h2z hR (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have h2 : ‖z ^ 3 / 2‖ = (1 / 2 : ℝ) * ‖z‖ ^ 3 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]; ring
    have hz_nn : 0 ≤ ‖z‖ ^ 3 := by positivity
    linarith [norm_sub_le (-(2 + z) * R) (z ^ 3 / 2)]
  rw [hid, norm_div]
  exact (div_le_self (norm_nonneg _) hden_ge).trans hnum

/-- Asymptotic second-order consistency of `trapezoidalSymbol`:
$\delta_{\mathrm{trap}}(e^{-z}) - z = \mathcal{O}(z^3)$ as $z \to 0$. -/
theorem isBigO_trapezoidalSymbol_exp_neg_sub :
    (fun z : ℂ ↦ trapezoidalSymbol (Complex.exp (-z)) - z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 3) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  rw [norm_pow]
  exact norm_trapezoidalSymbol_exp_neg_sub_le
    (by have h := Metric.mem_ball.mp hz; rw [dist_zero_right] at h; linarith)

/-! ### Section 2: Standard CQ Contour, Weights, Discrete Convolution, and Composition Rule -/

/-- Bromwich contour convolution quadrature:
$K(\partial_t^{\Delta t}) g(t) = \frac{1}{2\pi i} \int_{\sigma - i\infty}^{\sigma + i\infty}
e^{s t} K(s^{\Delta t}) G(s)\,ds$. -/
@[expose] def cqContour (δ : ℂ → ℂ) (dt σ : ℝ) (K G : ℂ → ℂ) (t : ℝ) : ℂ :=
  bromwichHalfPlane σ (fun s ↦ K (cqDiscreteSymbol δ dt s) * G s) t

/-- Definitional unfolding of `cqContour`. -/
lemma cqContour_def (δ : ℂ → ℂ) (dt σ : ℝ) (K G : ℂ → ℂ) (t : ℝ) :
    cqContour δ dt σ K G t =
      bromwichHalfPlane σ (fun s ↦ K (cqDiscreteSymbol δ dt s) * G s) t := rfl

/-- Convolution quadrature weights $\omega_j(\Delta t)$ defined as the Taylor coefficients at $0$
of $\zeta \mapsto K(\delta(\zeta) / \Delta t)$. -/
@[expose] def cqWeight (δ : ℂ → ℂ) (dt : ℝ) (K : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j (fun ζ ↦ K (δ ζ / dt)) 0 / j.factorial

/-- Definitional unfolding of `cqWeight`. -/
lemma cqWeight_def (δ : ℂ → ℂ) (dt : ℝ) (K : ℂ → ℂ) (j : ℕ) :
    cqWeight δ dt K j = iteratedDeriv j (fun ζ ↦ K (δ ζ / dt)) 0 / j.factorial := rfl

/-- Zeroth convolution quadrature weight $\omega_0 = K(\delta(0) / \Delta t)$. -/
@[simp, grind =]
lemma cqWeight_zero (δ : ℂ → ℂ) (dt : ℝ) (K : ℂ → ℂ) :
    cqWeight δ dt K 0 = K (δ 0 / dt) := by simp [cqWeight_def]

/-- Discrete convolution quadrature applied to a continuous-time function $g$ at grid step $n$:
$(K(\partial_t^{\Delta t}) g)(t_n) = \sum_{j=0}^n \omega_{n-j} g(j \Delta t)$. -/
@[expose] def cqDiscrete (δ : ℂ → ℂ) (dt : ℝ) (K : ℂ → ℂ) (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), cqWeight δ dt K (n - j) * g (j * dt)

/-- Definitional unfolding of `cqDiscrete`. -/
lemma cqDiscrete_def (δ : ℂ → ℂ) (dt : ℝ) (K : ℂ → ℂ) (g : ℝ → ℂ) (n : ℕ) :
    cqDiscrete δ dt K g n = ∑ j ∈ Finset.range (n + 1), cqWeight δ dt K (n - j) * g (j * dt) := rfl

/-- Discrete convolution quadrature applied to a grid sequence $u : \mathbb{N} \to \mathbb{C}$:
$(K(\partial_t^{\Delta t}) u)_n = \sum_{j=0}^n \omega_{n-j} u_j$. -/
@[expose] def cqDiscreteSeq (δ : ℂ → ℂ) (dt : ℝ) (K : ℂ → ℂ) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), cqWeight δ dt K (n - j) * u j

/-- Definitional unfolding of `cqDiscreteSeq`. -/
lemma cqDiscreteSeq_def (δ : ℂ → ℂ) (dt : ℝ) (K : ℂ → ℂ) (u : ℕ → ℂ) (n : ℕ) :
    cqDiscreteSeq δ dt K u n = ∑ j ∈ Finset.range (n + 1), cqWeight δ dt K (n - j) * u j := rfl

/-- `cqDiscrete` is `cqDiscreteSeq` evaluated on the sampled sequence $j \mapsto g(j \Delta t)$. -/
@[simp]
lemma cqDiscrete_eq_cqDiscreteSeq (δ : ℂ → ℂ) (dt : ℝ) (K : ℂ → ℂ) (g : ℝ → ℂ) (n : ℕ) :
    cqDiscrete δ dt K g n = cqDiscreteSeq δ dt K (fun j ↦ g (j * dt)) n := rfl

private lemma taylor_coeff_eq_circleIntegral {F : ℂ → ℂ} {R r : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (hr0 : 0 < r) (hrR : r < R) (j : ℕ) :
    iteratedDeriv j F 0 / j.factorial =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, r), F ζ / ζ ^ (j + 1) := by
  have hcl := hF.mono (Metric.closedBall_subset_ball hrR)
  have hcauchy := hcl.circleIntegral_one_div_sub_center_pow_smul hr0 j
  simp only [sub_zero, smul_eq_mul] at hcauchy
  have hcongr : (∮ ζ in C(0, r), F ζ / ζ ^ (j + 1)) =
      ∮ ζ in C(0, r), 1 / ζ ^ (j + 1) * F ζ :=
    circleIntegral.integral_congr hr0.le fun _ _ ↦ by ring
  rw [hcongr, hcauchy]
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [hpi, Nat.factorial_ne_zero j]

private lemma norm_taylor_coeff_le {F : ℂ → ℂ} {R r M : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (hr0 : 0 < r) (hrR : r < R)
    (hM : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖F ζ‖ ≤ M) (j : ℕ) :
    ‖iteratedDeriv j F 0 / j.factorial‖ ≤ M / r ^ j := by
  rw [taylor_coeff_eq_circleIntegral hF hr0 hrR j, norm_mul, norm_inv]
  have hpi : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  rw [hpi]
  have hbound : ‖∮ ζ in C(0, r), F ζ / ζ ^ (j + 1)‖ ≤ 2 * Real.pi * r * (M / r ^ (j + 1)) :=
    circleIntegral.norm_integral_le_of_norm_le_const hr0.le fun ζ hζ ↦ by
      have hζr : ‖ζ‖ = r := by simpa using hζ
      rw [norm_div, norm_pow, hζr]
      exact div_le_div_of_nonneg_right (hM ζ hζ) (by positivity)
  calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, r), F ζ / ζ ^ (j + 1)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (M / r ^ (j + 1))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = M / r ^ j := by rw [pow_succ']; field_simp [Real.pi_ne_zero, hr0.ne']

/-- Holomorphy of $\zeta \mapsto K(\delta(\zeta) / \Delta t)$ on the open unit disk when $\delta$
is A-stable on `Metric.ball 0 1` and $\Delta t > 0$. -/
theorem differentiableOn_comp_cqSymbol {δ K : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hK : DifferentiableOn ℂ K {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (fun ζ ↦ K (δ ζ / dt)) (Metric.ball 0 1) :=
  hK.comp (hδ_diff.div_const (dt : ℂ)) fun ζ hζ ↦ by
    change 0 < (δ ζ / (dt : ℂ)).re
    rw [Complex.div_ofReal_re]
    exact div_pos (hδ_re ζ (by simpa [Metric.mem_ball] using hζ)) hdt

/-- **Cauchy circle integral formula for `cqWeight`**: for $0 < r < 1$,
$\omega_j(\Delta t) = \frac{1}{2\pi i} \oint_{|\zeta| = r}
\frac{K(\delta(\zeta) / \Delta t)}{\zeta^{j + 1}}\,d\zeta$. -/
theorem cqWeight_eq_circleIntegral {δ K : ℂ → ℂ} {dt r : ℝ} (hdt : 0 < dt)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hK : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    (hr0 : 0 < r) (hr1 : r < 1) (j : ℕ) :
    cqWeight δ dt K j =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, r), K (δ ζ / dt) / ζ ^ (j + 1) :=
  taylor_coeff_eq_circleIntegral (differentiableOn_comp_cqSymbol hdt hδ_diff hδ_re hK) hr0 hr1 j

/-- **Generating power series expansion for `cqWeight`**: for every $\|\zeta\| < 1$,
$\sum_{j=0}^\infty \omega_j(\Delta t)\,\zeta^j = K(\delta(\zeta) / \Delta t)$. -/
theorem hasSum_cqWeight {δ K : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hK : DifferentiableOn ℂ K {s : ℂ | 0 < s.re}) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun j : ℕ ↦ cqWeight δ dt K j * ζ ^ j) (K (δ ζ / dt)) := by
  refine (Complex.hasSum_taylorSeries_on_ball
    (differentiableOn_comp_cqSymbol hdt hδ_diff hδ_re hK)
    (by simpa [Metric.mem_ball] using hζ)).congr_fun fun j ↦ ?_
  simp only [cqWeight_def, sub_zero, smul_eq_mul, div_eq_mul_inv]; ring

/-- Unit-disk power series expansion for `bdf2Symbol` CQ weights. -/
theorem hasSum_cqWeight_bdf2 {K : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt)
    (hK : DifferentiableOn ℂ K {s : ℂ | 0 < s.re}) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun j : ℕ ↦ cqWeight bdf2Symbol dt K j * ζ ^ j) (K (bdf2Symbol ζ / dt)) :=
  hasSum_cqWeight hdt differentiable_bdf2Symbol.differentiableOn
    (fun _ ↦ re_bdf2Symbol_pos_of_norm_lt_one) hK hζ

/-- Unit-disk power series expansion for `trapezoidalSymbol` CQ weights. -/
theorem hasSum_cqWeight_trapezoidal {K : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt)
    (hK : DifferentiableOn ℂ K {s : ℂ | 0 < s.re}) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun j : ℕ ↦ cqWeight trapezoidalSymbol dt K j * ζ ^ j)
      (K (trapezoidalSymbol ζ / dt)) :=
  hasSum_cqWeight hdt differentiableOn_trapezoidalSymbol
    (fun _ ↦ re_trapezoidalSymbol_pos_of_norm_lt_one) hK hζ

/-- **Contour-to-discrete identity for standard CQ**: for smooth causal $g \in C^2(\mathbb{R})$
($g(t) = 0$ for $t \le 0$), `cqContour` at $t_n = n \Delta t$ equals `cqDiscrete`:
$$K(\partial_t^{\Delta t}) g(t_n) = \sum_{j = 0}^n \omega_{n - j} g(t_j).$$ -/
theorem cqContour_eq_cqDiscrete {δ K : ℂ → ℂ} {dt σ : ℝ} {g : ℝ → ℂ}
    (hdt : 0 < dt) (hσ : 0 < σ)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hK : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    (hg : ContDiff ℝ 2 g) (hcausal : ∀ t : ℝ, t ≤ 0 → g t = 0)
    (hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖iteratedDeriv 2 g t‖) (Ioi 0))
    (n : ℕ) :
    cqContour δ dt σ K (oneSidedLaplace g) (n * dt) = cqDiscrete δ dt K g n := by
  let F : ℂ → ℂ := fun ζ ↦ K (δ ζ / dt)
  have hF_diff := differentiableOn_comp_cqSymbol hdt hδ_diff hδ_re hK
  let ρ : ℝ := Real.exp (-σ * dt)
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let r : ℝ := (ρ + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hρr : ρ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr_mem : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by simp [abs_of_pos hr0]
  obtain ⟨ζm, -, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn ⟨(r : ℂ), hr_mem⟩
    ((hF_diff.continuousOn.mono (Metric.sphere_subset_ball hr1)).norm)
  let M : ℝ := ‖F ζm‖
  have hω_bound : ∀ j : ℕ, ‖cqWeight δ dt K j‖ ≤ M / r ^ j :=
    fun j ↦ norm_taylor_coeff_le hF_diff hr0 hr1 (fun ζ hζ ↦ hmax hζ) j
  have h0 : ∀ j < 2, iteratedDeriv j g 0 = 0 :=
    fun j hj ↦ iteratedDeriv_zero_of_causal hg hcausal hj.le
  have hint0 := (integrableOn_and_oneSidedLaplace_eq_of_iteratedDeriv_zero hσ hg h0 hint2).1
  let C₂ : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-σ * u) * ‖iteratedDeriv 2 g u‖
  have hG_vert_int : Integrable (fun y : ℝ ↦ ‖oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)‖)
      volume := by
    have hcont_G : Continuous (fun y : ℝ ↦ oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
      (continuousOn_oneSidedLaplace hg.continuous.aestronglyMeasurable hint0).comp_continuous
        (by fun_prop) fun _ ↦ by simp
    refine ((integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).const_mul (C₂ / σ ^ 2)).mono'
      hcont_G.norm.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hsq : ‖s‖ ^ 2 = σ ^ 2 * (1 + (σ⁻¹ * y) ^ 2) := by
      have h1 : ‖s‖ ^ 2 = σ ^ 2 + y ^ 2 := by
        simpa [s, sq, Complex.normSq_apply] using (Complex.normSq_eq_norm_sq s).symm
      rw [h1]; field_simp [hσ.ne']
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖oneSidedLaplace g s‖
        ≤ ‖s‖⁻¹ ^ 2 * C₂ :=
          norm_oneSidedLaplace_le_of_iteratedDeriv_zero hσ hg h0 hint2 (by simp [s])
      _ = (C₂ / σ ^ 2) * (1 + (σ⁻¹ * y) ^ 2)⁻¹ := by
          rw [inv_pow, ← div_eq_inv_mul, hsq]; field_simp [hσ.ne']
  let tn : ℝ := (n : ℝ) * dt
  let term : ℕ → ℂ → ℂ := fun j s ↦
    Complex.exp (s * (tn : ℂ)) *
      (cqWeight δ dt K j * Complex.exp (-s * (((j : ℝ) * dt : ℝ) : ℂ)) * oneSidedLaplace g s)
  have hterm_norm : ∀ (j : ℕ) (y : ℝ),
      ‖term j ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (Real.exp (σ * tn) * M * (ρ / r) ^ j) *
          ‖oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := fun j y ↦ by
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hs_re : s.re = σ := by simp [s]
    have hexp1 : ‖Complex.exp (s * (tn : ℂ))‖ = Real.exp (σ * tn) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, hs_re]
    have hexp2 : ‖Complex.exp (-s * (((j : ℝ) * dt : ℝ) : ℂ))‖ = ρ ^ j := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, hs_re,
        show -σ * ((j : ℝ) * dt) = (j : ℕ) * (-σ * dt) by ring, Real.exp_nat_mul]
    simp only [term, norm_mul, hexp1, hexp2]
    calc Real.exp (σ * tn) * (‖cqWeight δ dt K j‖ * ρ ^ j * ‖oneSidedLaplace g s‖)
        ≤ Real.exp (σ * tn) * ((M / r ^ j) * ρ ^ j * ‖oneSidedLaplace g s‖) := by
          gcongr; exact hω_bound j
      _ = (Real.exp (σ * tn) * M * (ρ / r) ^ j) * ‖oneSidedLaplace g s‖ := by
          rw [div_eq_mul_inv M (r ^ j), div_eq_mul_inv ρ r, mul_pow, inv_pow]; ring
  have hterm_int : ∀ j : ℕ, Complex.VerticalIntegrable (term j) σ := fun j ↦ by
    have hcont_t : Continuous (fun y : ℝ ↦ term j ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
      dsimp [term]
      refine (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (tn : ℂ))).mul
        (((by fun_prop : Continuous fun y : ℝ ↦
          cqWeight δ dt K j * Complex.exp
            (-((σ : ℂ) + (y : ℂ) * Complex.I) * (((j : ℝ) * dt : ℝ) : ℂ)))).mul ?_)
      exact (continuousOn_oneSidedLaplace hg.continuous.aestronglyMeasurable hint0).comp_continuous
        (by fun_prop) fun _ ↦ by simp
    exact (hG_vert_int.const_mul _).mono' hcont_t.aestronglyMeasurable
      (Eventually.of_forall (hterm_norm j))
  have hterm_sum : Summable (fun j : ℕ ↦ ∫ y : ℝ, ‖term j ((σ : ℂ) + (y : ℂ) * Complex.I)‖) := by
    let IG : ℝ := ∫ y : ℝ, ‖oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)‖
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hρr)).mul_left
        (Real.exp (σ * tn) * M * IG))
    calc ∫ y : ℝ, ‖term j ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ∫ y : ℝ, (Real.exp (σ * tn) * M * (ρ / r) ^ j) *
            ‖oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)‖ :=
          integral_mono (hterm_int j).norm (hG_vert_int.const_mul _) (hterm_norm j)
      _ = (Real.exp (σ * tn) * M * IG) * (ρ / r) ^ j := by rw [integral_const_mul]; ring
  have hline_eq : ∀ y : ℝ,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (tn : ℂ)) *
        (K (cqDiscreteSymbol δ dt ((σ : ℂ) + (y : ℂ) * Complex.I)) *
          oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      ∑' j : ℕ, term j ((σ : ℂ) + (y : ℂ) * Complex.I) := fun y ↦ by
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    set ζ : ℂ := Complex.exp (-s * dt)
    have hζ : ‖ζ‖ < 1 := by simpa [ζ, s, Complex.norm_exp, Complex.re_mul_ofReal, ρ] using hρ1
    have hsum_F := hasSum_cqWeight hdt hδ_diff hδ_re hK hζ
    have hpow_ζ : ∀ j : ℕ, ζ ^ j = Complex.exp (-s * (((j : ℝ) * dt : ℝ) : ℂ)) := fun j ↦ by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    exact (((hsum_F.mul_right (oneSidedLaplace g s)).mul_left
      (Complex.exp (s * (tn : ℂ)))).congr_fun fun j ↦ by simp only [term, hpow_ζ j]).tsum_eq.symm
  change verticalLineIntegral σ (fun s ↦
    Complex.exp (s * (tn : ℂ)) * (K (cqDiscreteSymbol δ dt s) * oneSidedLaplace g s)) = _
  rw [verticalLineIntegral_congr (f := fun s ↦ Complex.exp (s * (tn : ℂ)) *
    (K (cqDiscreteSymbol δ dt s) * oneSidedLaplace g s))
    (g := fun s ↦ ∑' j : ℕ, term j s) hline_eq,
    verticalLineIntegral_tsum hterm_int hterm_sum]
  have heval_j : ∀ j : ℕ, verticalLineIntegral σ (term j) =
      cqWeight δ dt K j * g (((n : ℝ) - (j : ℝ)) * dt) := fun j ↦ by
    have hrew : term j = fun s : ℂ ↦ cqWeight δ dt K j *
        (Complex.exp (s * (tn : ℂ)) *
          (Complex.exp (-s * (((j : ℝ) * dt : ℝ) : ℂ)) * oneSidedLaplace g s)) := by
      ext s; dsimp [term]; ring
    rw [hrew, verticalLineIntegral_const_mul, ← bromwichHalfPlane_def,
      bromwichHalfPlane_cexp_neg_mul,
      bromwichHalfPlane_oneSidedLaplace_eq hσ hg hcausal hint2]
    dsimp [tn]; rw [sub_mul]
  simp_rw [heval_j]
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : n + 1 - 1 - j = n - j := by omega
    rw [hsub1]
    congr 2; rw [Nat.cast_sub hle, sub_sub_cancel]
  · intro j hj
    have hj_not : j ∉ Finset.range (n + 1) := hj
    have hgt : n + 1 ≤ j := by simpa [Finset.mem_range] using hj_not
    have hle : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : n ≤ j)
    have hneg : ((n : ℝ) - (j : ℝ)) * dt ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hdt.le
    rw [hcausal _ hneg, mul_zero]

/-- **Cauchy product of Taylor coefficients**: if $F_1, F_2 : \mathbb{C} \to \mathbb{C}$ are
analytic at $0$, the $n$-th Taylor coefficient of $F_1 F_2$ at $0$ is the discrete Cauchy
convolution of their Taylor coefficients. -/
theorem taylorCoeff_mul {F₁ F₂ : ℂ → ℂ} (h₁ : AnalyticAt ℂ F₁ 0) (h₂ : AnalyticAt ℂ F₂ 0)
    (n : ℕ) :
    iteratedDeriv n (fun ζ ↦ F₁ ζ * F₂ ζ) 0 / n.factorial =
      ∑ k ∈ Finset.range (n + 1),
        (iteratedDeriv (n - k) F₁ 0 / (n - k).factorial) *
          (iteratedDeriv k F₂ 0 / k.factorial) := by
  rw [iteratedDeriv_fun_mul h₁.contDiffAt h₂.contDiffAt, Finset.sum_div,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub1 : n + 1 - 1 - i = n - i := by omega
  have hsub2 : n - (n - i) = i := Nat.sub_sub_self hle
  rw [hsub1, hsub2]
  have hchoose : ((n.choose (n - i) : ℕ) : ℂ) * (n - i).factorial * i.factorial = n.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n i)
    rw [hsub2] at this; exact_mod_cast this
  have hif : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hnf : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have htot : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hif, hnf, htot]
  linear_combination iteratedDeriv (n - i) F₁ 0 * iteratedDeriv i F₂ 0 * hchoose

/-- **Composition rule for CQ weights**:
$\omega_n(K_1 K_2) = \sum_{k=0}^n \omega_{n-k}(K_1)\,\omega_k(K_2)$ whenever
$\zeta \mapsto K_1(\delta(\zeta)/\Delta t)$ and $\zeta \mapsto K_2(\delta(\zeta)/\Delta t)$ are
analytic at $0$. -/
theorem cqWeight_mul {δ K₁ K₂ : ℂ → ℂ} {dt : ℝ}
    (h₁ : AnalyticAt ℂ (fun ζ ↦ K₁ (δ ζ / dt)) 0)
    (h₂ : AnalyticAt ℂ (fun ζ ↦ K₂ (δ ζ / dt)) 0) (n : ℕ) :
    cqWeight δ dt (fun s ↦ K₁ s * K₂ s) n =
      ∑ k ∈ Finset.range (n + 1), cqWeight δ dt K₁ (n - k) * cqWeight δ dt K₂ k :=
  taylorCoeff_mul h₁ h₂ n

/-- CQ weights of $K \equiv 1$: $\omega_0 = 1$ and $\omega_j = 0$ for $j \ge 1$. -/
@[simp]
lemma cqWeight_const_one (δ : ℂ → ℂ) (dt : ℝ) (j : ℕ) :
    cqWeight δ dt (fun _ ↦ 1) j = if j = 0 then 1 else 0 := by
  rcases j with _ | j <;> simp [cqWeight_def, iteratedDeriv_const]

/-- `cqDiscreteSeq` for $K \equiv 1$ is the identity operator on sequences. -/
@[simp]
lemma cqDiscreteSeq_const_one (δ : ℂ → ℂ) (dt : ℝ) (u : ℕ → ℂ) (n : ℕ) :
    cqDiscreteSeq δ dt (fun _ ↦ 1) u n = u n := by
  rw [cqDiscreteSeq_def]
  have h : ∀ j ∈ Finset.range (n + 1),
      cqWeight δ dt (fun _ ↦ 1) (n - j) * u j = if j = n then u n else 0 := fun j hj ↦ by
    have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [cqWeight_const_one]
    split_ifs with h1 h2
    · subst h2; simp
    · omega
    · omega
    · simp
  rw [Finset.sum_congr rfl h]; simp

/-- Causal prefix invariance of `cqDiscreteSeq`: step $n$ depends only on $u_0, \dots, u_n$. -/
lemma cqDiscreteSeq_congr_le {δ K : ℂ → ℂ} {dt : ℝ} {u₁ u₂ : ℕ → ℂ} {n : ℕ}
    (h : ∀ j ≤ n, u₁ j = u₂ j) :
    cqDiscreteSeq δ dt K u₁ n = cqDiscreteSeq δ dt K u₂ n :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- **Composition rule for discrete CQ operators**:
$K_1(\partial_t^{\Delta t})(K_2(\partial_t^{\Delta t}) u)_n =
(K_1 K_2)(\partial_t^{\Delta t}) u_n$. -/
theorem cqDiscreteSeq_comp {δ K₁ K₂ : ℂ → ℂ} {dt : ℝ}
    (h₁ : AnalyticAt ℂ (fun ζ ↦ K₁ (δ ζ / dt)) 0)
    (h₂ : AnalyticAt ℂ (fun ζ ↦ K₂ (δ ζ / dt)) 0) (u : ℕ → ℂ) (n : ℕ) :
    cqDiscreteSeq δ dt K₁ (cqDiscreteSeq δ dt K₂ u) n =
      cqDiscreteSeq δ dt (fun s ↦ K₁ s * K₂ s) u n := by
  simp only [cqDiscreteSeq_def, cqWeight_mul h₁ h₂]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · rintro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range, Sigma.mk.inj_iff] at hp₁ hp₂ heq
    rcases heq with ⟨hj, hsub⟩
    have hj' : j₁ = j₂ := hj
    have hkj : k₁ = k₂ := by
      have hsub' : k₁ - j₁ = k₂ - j₂ := eq_of_heq hsub
      omega
    subst hj' hkj; rfl
  · rintro ⟨j, m⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact ⟨⟨j + m, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp⟩
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    rw [show n - j - (k - j) = n - k by omega, mul_assoc]

/-- **Discrete CQ inversion equivalence**: when $K(\delta(\zeta)/\Delta t)$ and
$K_{\mathrm{inv}}(\delta(\zeta)/\Delta t)$ are analytic and multiplicative inverses near
$\zeta = 0$, solving $\sum_{j=0}^n \omega_{n-j}(K) u_j = g(t_n)$ ($0 \le n \le N$) is equivalent
to evaluating $u_n = \sum_{j=0}^n \omega_{n-j}(K_{\mathrm{inv}}) g(t_j)$ ($0 \le n \le N$). -/
theorem cqDiscreteSeq_eq_iff_inv {δ K KInv : ℂ → ℂ} {dt : ℝ}
    (hK : AnalyticAt ℂ (fun ζ ↦ K (δ ζ / dt)) 0)
    (hKInv : AnalyticAt ℂ (fun ζ ↦ KInv (δ ζ / dt)) 0)
    (hinv : (fun ζ ↦ K (δ ζ / dt) * KInv (δ ζ / dt)) =ᶠ[𝓝 0] fun _ ↦ 1)
    (u : ℕ → ℂ) (g : ℝ → ℂ) (N : ℕ) :
    (∀ n ≤ N, cqDiscreteSeq δ dt K u n = g (n * dt)) ↔
      (∀ n ≤ N, u n = cqDiscrete δ dt KInv g n) := by
  have hwt1 : ∀ j : ℕ, cqWeight δ dt (fun s ↦ K s * KInv s) j = cqWeight δ dt (fun _ ↦ 1) j :=
    fun j ↦ by simp only [cqWeight_def, hinv.iteratedDeriv_eq j]
  have hwt2 : ∀ j : ℕ,
      cqWeight δ dt (fun s ↦ KInv s * K s) j = cqWeight δ dt (fun _ ↦ 1) j := fun j ↦ by
    have hinv' : (fun ζ ↦ KInv (δ ζ / dt) * K (δ ζ / dt)) =ᶠ[𝓝 0] fun _ ↦ 1 :=
      hinv.mono fun _ hζ ↦ by dsimp only at hζ ⊢; rw [mul_comm, hζ]
    simp only [cqWeight_def, hinv'.iteratedDeriv_eq j]
  constructor
  · intro h n hn
    calc u n = cqDiscreteSeq δ dt (fun _ ↦ 1) u n := (cqDiscreteSeq_const_one δ dt u n).symm
      _ = cqDiscreteSeq δ dt (fun s ↦ KInv s * K s) u n := by simp only [cqDiscreteSeq_def, hwt2]
      _ = cqDiscreteSeq δ dt KInv (cqDiscreteSeq δ dt K u) n :=
          (cqDiscreteSeq_comp hKInv hK u n).symm
      _ = cqDiscreteSeq δ dt KInv (fun j ↦ g (j * dt)) n :=
          cqDiscreteSeq_congr_le fun j hj ↦ h j (hj.trans hn)
      _ = cqDiscrete δ dt KInv g n := rfl
  · intro h n hn
    calc cqDiscreteSeq δ dt K u n
        = cqDiscreteSeq δ dt K (cqDiscrete δ dt KInv g) n :=
          cqDiscreteSeq_congr_le fun j hj ↦ h j (hj.trans hn)
      _ = cqDiscreteSeq δ dt (fun s ↦ K s * KInv s) (fun j ↦ g (j * dt)) n :=
          cqDiscreteSeq_comp hK hKInv (fun j ↦ g (j * dt)) n
      _ = cqDiscreteSeq δ dt (fun _ ↦ 1) (fun j ↦ g (j * dt)) n := by
          simp only [cqDiscreteSeq_def, hwt1]
      _ = g (n * dt) := cqDiscreteSeq_const_one δ dt (fun j ↦ g (j * dt)) n

end Papers.arxiv_2203_00996

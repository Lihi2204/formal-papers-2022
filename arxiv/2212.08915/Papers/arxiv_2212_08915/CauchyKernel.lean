module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Gabor frame operator for the Cauchy kernel", arXiv:2212.08915 (v1),
   https://arxiv.org/abs/2212.08915v1, DOI: https://doi.org/10.1090/spmj/1825. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Gabor.Duality

import PaperLib.Analysis.Gabor.RonShen
import PaperLib.Analysis.SpecialFunctions.ComplexSinc

/-!
# Cauchy Kernel Gabor Systems, Exact Fourier Transforms, Symmetries, and Critical Zak Bounds

Foundational formalization of Sections 1 and 2a of Yurii Belov, Aleksei Kulikov, and
Yurii Lyubarskii, *Gabor frame operator for the Cauchy kernel* (`arXiv:2212.08915v1`,
`main.tex`), under standard Lean axioms.

For a complex parameter $w \in \mathbb{C} \setminus i\mathbb{R}$ (`w.re ≠ 0`), we study the Cauchy
kernel $g_w(t) = (t - i w)^{-1}$ in $L^2(\mathbb{R}, \mathbb{C})$ and its regular Gabor system
$\mathfrak{G}(g_w; \alpha, \beta) =
  \{e^{2\pi i \beta n t} (t - \alpha m - i w)^{-1}\}_{m, n \in \mathbb{Z}}$.
Specifically, this module establishes:

1. **Cauchy kernel & Gabor atoms**: continuity, exact squared modulus, $L^2(\mathbb{R})$
   membership iff $\mathrm{Re}\,w \ne 0$, the bundled $L^2$ window `cauchyKernelLp`, and pointwise
   evaluation of time-frequency shifted Cauchy atoms (`cauchyKernel_atom_eq`).
2. **Exact Fourier transforms**: $L^1 \cap L^2$ regularity and Fourier inversion connecting
   one-sided exponentials (`oneSidedExpNeg`, `oneSidedExpPos`) to `cauchyKernel (w : ℂ)` and
   `cauchyKernel (-w : ℂ)` via `Lp.fourierTransformₗᵢ`, together with the compactly supported
   exponential spectrum of the complex sine-quotient kernel `sinDivKernel`.
3. **Symmetry reductions & lattice normalization**: invariance of `IsGaborFrame`,
   `lowerFrameBound`, and `upperFrameBound` under replacing $w \in \mathbb{C} \setminus i\mathbb{R}$
   by $|\mathrm{Re}\,w| > 0$ via translation and complex conjugation, and the scaling law reducing
   $(\alpha, \beta; w)$ to $(\alpha\beta, 1; \beta |\mathrm{Re}\,w|)$.
4. **Critical hyperbola $\alpha\beta = 1$**: explicit regularized scaled Zak transform
   `cauchyZakReg` on $[0, \alpha] \times [0, \alpha^{-1}]$, its $L^2$ identification with
   `zakTransformScaledLp` via Hilbert-frame inner products (avoiding conditionally convergent
   series), and the exact optimal critical frame bounds $A(\alpha, \alpha^{-1}; w)$ and
   $B(\alpha, \alpha^{-1}; w)$, together with concrete non-vacuity and sharpness witnesses.

## Main declarations

- Cauchy kernel & Gabor system (`Papers.arxiv_2212_08915`): `cauchyKernel`, `cauchyKernel_def`,
  `cauchyKernel_apply`, `sub_I_mul_ne_zero`, `continuous_cauchyKernel`, `norm_cauchyKernel_sq`,
  `memLp_two_cauchyKernel`, `cauchyKernelLp`, `cauchyKernelLp_def`, `coeFn_cauchyKernelLp`,
  `cauchyKernel_atom_eq`, `not_memLp_two_cauchyKernel_of_re_eq_zero`,
  `not_isGaborFrame_cauchyKernel_of_re_eq_zero`.
- Exact Fourier transforms (`Papers.arxiv_2212_08915`): `oneSidedExpNeg`, `oneSidedExpNeg_def`,
  `oneSidedExpNeg_apply`, `oneSidedExpPos`, `oneSidedExpPos_def`, `oneSidedExpPos_apply`,
  `integrable_oneSidedExpNeg`, `memLp_two_oneSidedExpNeg`, `fourierInv_oneSidedExpNeg`,
  `coeFn_fourier_cauchyKernelLp`, `integrable_oneSidedExpPos`, `memLp_two_oneSidedExpPos`,
  `fourierInv_oneSidedExpPos`, `coeFn_fourier_cauchyKernelLp_neg`, `sinDivKernel`,
  `sinDivKernel_def`, `sinDivKernel_apply`, `continuous_sinDivKernel`, `memLp_two_sinDivKernel`,
  `sinDivKernelLp`, `sinDivKernelLp_def`, `coeFn_sinDivKernelLp`, `fourierInv_sinDivKernelSpectrum`,
  `coeFn_fourier_sinDivKernelLp`.
- Symmetry & scaling (`Papers.arxiv_2212_08915`): `isGaborFrame_cauchyKernel_iff_abs_re`,
  `lowerFrameBound_cauchyKernel_eq_abs_re`, `upperFrameBound_cauchyKernel_eq_abs_re`,
  `isGaborFrame_cauchyKernel_iff_norm`, `lowerFrameBound_cauchyKernel_mul_one`,
  `upperFrameBound_cauchyKernel_mul_one`.
- Critical hyperbola Zak transform & sharp bounds (`Papers.arxiv_2212_08915`): `cauchyZakReg`,
  `cauchyZakReg_def`, `cauchyZakReg_apply`, `continuousOn_cauchyZakReg`,
  `coeFn_zakTransformScaledLp_cauchyKernelLp`, `isGaborFrame_cauchyKernel_critical`,
  `lowerFrameBound_cauchyKernel_critical`, `upperFrameBound_cauchyKernel_critical`,
  `isGaborFrame_cauchyKernel_one_one_one`.

## Source correspondence

From `main.tex` (`arXiv:2212.08915v1`):
- Section 1, Cauchy kernel, Gabor system, and frame bounds:
  `cauchyKernel`, `cauchyKernelLp`, `cauchyKernel_atom_eq`,
  `isGaborFrame_cauchyKernel_iff_abs_re`, `lowerFrameBound_cauchyKernel_eq_abs_re`,
  `upperFrameBound_cauchyKernel_eq_abs_re`.
- Section 1, critical hyperbola $\alpha\beta = 1$ Zak transform and optimal bounds:
  `cauchyZakReg`, `continuousOn_cauchyZakReg`, `coeFn_zakTransformScaledLp_cauchyKernelLp`,
  `isGaborFrame_cauchyKernel_critical`, `lowerFrameBound_cauchyKernel_critical`,
  `upperFrameBound_cauchyKernel_critical`, `isGaborFrame_cauchyKernel_one_one_one`.
- Section 1 & Section 3 spectral identities: `oneSidedExpNeg`, `oneSidedExpPos`,
  `fourierInv_oneSidedExpNeg`, `coeFn_fourier_cauchyKernelLp`, `fourierInv_oneSidedExpPos`,
  `coeFn_fourier_cauchyKernelLp_neg`, `sinDivKernel`, `sinDivKernelLp`,
  `fourierInv_sinDivKernelSpectrum`, `coeFn_fourier_sinDivKernelLp`.
- Section 2a, normalization and Remark:
  `isGaborFrame_cauchyKernel_iff_norm`, `lowerFrameBound_cauchyKernel_mul_one`,
  `upperFrameBound_cauchyKernel_mul_one`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_08915

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

/-! ### 1. The Cauchy kernel and its Gabor system -/

/-- The Cauchy kernel $g_w(t) = (t - i w)^{-1}$ on $\mathbb{R}$ for complex parameter $w$. -/
def cauchyKernel (w : ℂ) (t : ℝ) : ℂ := ((t : ℂ) - Complex.I * w)⁻¹
theorem cauchyKernel_def (w : ℂ) :
    cauchyKernel w = fun t : ℝ ↦ ((t : ℂ) - Complex.I * w)⁻¹ := by rfl
@[simp, grind =] theorem cauchyKernel_apply (w : ℂ) (t : ℝ) :
    cauchyKernel w t = ((t : ℂ) - Complex.I * w)⁻¹ := by rfl

/-- When `w.re ≠ 0`, the denominator `(t : ℂ) - i w` never vanishes on `ℝ`. -/
theorem sub_I_mul_ne_zero {w : ℂ} (hw : w.re ≠ 0) (t : ℝ) : (t : ℂ) - Complex.I * w ≠ 0 := by
  intro h; have him := congrArg Complex.im h; simp [hw] at him

/-- For `w ∈ ℂ` with `w.re ≠ 0`, `cauchyKernel w` is continuous on `ℝ`. -/
theorem continuous_cauchyKernel {w : ℂ} (hw : w.re ≠ 0) : Continuous (cauchyKernel w) := by
  rw [cauchyKernel_def]; exact Continuous.inv₀ (by fun_prop) (sub_I_mul_ne_zero hw)

/-- Squared modulus of `cauchyKernel w` at `t : ℝ`:
`‖cauchyKernel w t‖ ^ 2 = ((t + w.im) ^ 2 + w.re ^ 2)⁻¹`. -/
theorem norm_cauchyKernel_sq (w : ℂ) (t : ℝ) :
    ‖cauchyKernel w t‖ ^ 2 = ((t + w.im) ^ 2 + w.re ^ 2)⁻¹ := by
  rw [cauchyKernel_apply, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  congr 1
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_sub, sub_neg_eq_add, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im]; ring

private lemma integrable_inv_add_sq {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun s : ℝ ↦ (s ^ 2 + c ^ 2)⁻¹) (volume : Measure ℝ) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  let C : ℝ := max 1 (c ^ 2)⁻¹
  have hcont : Continuous (fun s : ℝ ↦ (((s ^ 2 + c ^ 2)⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun s ↦ by positivity)
  have hW : MemWienerShiftSpace (fun s : ℝ ↦ (((s ^ 2 + c ^ 2)⁻¹ : ℝ) : ℂ)) :=
    memWienerShiftSpace_of_inv_one_add_sq hcont.aestronglyMeasurable (C := C) (by positivity)
      fun s ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← one_div,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hm := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (c ^ 2)⁻¹) hc2.le
        rw [inv_mul_cancel₀ hc2.ne'] at hm
        nlinarith [le_max_left (1 : ℝ) (c ^ 2)⁻¹, sq_nonneg s]
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp hW.integrable

/-- For `w ∈ ℂ` with `w.re ≠ 0`, `cauchyKernel w` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_cauchyKernel {w : ℂ} (hw : w.re ≠ 0) :
    MemLp (cauchyKernel w) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_cauchyKernel hw).aestronglyMeasurable]
  simp_rw [norm_cauchyKernel_sq]; exact (integrable_inv_add_sq hw).comp_add_right w.im

/-- The `L²(ℝ, ℂ)` element represented by `cauchyKernel w` when `w.re ≠ 0`. -/
def cauchyKernelLp (w : ℂ) (hw : w.re ≠ 0) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_cauchyKernel hw).toLp (cauchyKernel w)
theorem cauchyKernelLp_def (w : ℂ) (hw : w.re ≠ 0) :
    cauchyKernelLp w hw = (memLp_two_cauchyKernel hw).toLp (cauchyKernel w) := by rfl

/-- Almost-everywhere evaluation of `cauchyKernelLp`. -/
theorem coeFn_cauchyKernelLp (w : ℂ) (hw : w.re ≠ 0) :
    (⇑(cauchyKernelLp w hw) : ℝ → ℂ) =ᵐ[volume] cauchyKernel w :=
  (memLp_two_cauchyKernel hw).coeFn_toLp

/-- Explicit formula for the `(m, n)` time-frequency shifted Cauchy atom at `(α, β)`. -/
theorem cauchyKernel_atom_eq (w : ℂ) (α β : ℝ) (m n : ℤ) (t : ℝ) :
    Gabor.timeFreqShiftFun (α * m) (β * n) (cauchyKernel w) t =
      Complex.exp (2 * Real.pi * Complex.I * β * n * t) / (t - α * m - Complex.I * w) := by
  rw [timeFreqShiftFun_apply, cauchyKernel_apply, div_eq_mul_inv]
  congr 1 <;> (congr 1; push_cast; ring)

/-- Hypothesis-sharpness witness: when `w.re = 0`, `cauchyKernel w` does not lie in `L²(ℝ, ℂ)`. -/
theorem not_memLp_two_cauchyKernel_of_re_eq_zero {w : ℂ} (hw : w.re = 0) :
    ¬ MemLp (cauchyKernel w) 2 (volume : Measure ℝ) := by
  intro hm
  have hint := hm.norm.integrable_sq.comp_sub_right w.im
  simp_rw [norm_cauchyKernel_sq, hw, sq, zero_mul, add_zero, sub_add_cancel] at hint
  let M : ℝ := ∫ s : ℝ, (s * s)⁻¹; let ε : ℝ := (max 2 (M + 2))⁻¹
  have hmax : (2 : ℝ) ≤ max 2 (M + 2) := le_max_left 2 (M + 2)
  have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
  have hε_le_one : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hderiv : ∀ s ∈ Set.uIcc ε 1, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((s * s)⁻¹) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hε_le_one] at hs
    convert (hasDerivAt_inv (hε_pos.trans_le hs.1).ne').neg using 1; simp [sq]
  have hcont : ContinuousOn (fun s : ℝ ↦ (s * s)⁻¹) (Set.uIcc ε 1) := by
    rw [Set.uIcc_of_le hε_le_one]
    exact ContinuousOn.inv₀ (by fun_prop) fun s hs ↦
      mul_ne_zero (hε_pos.trans_le hs.1).ne' (hε_pos.trans_le hs.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [inv_one, sub_neg_eq_add, inv_inv, intervalIntegral.integral_of_le hε_le_one] at hftc
  have hle := setIntegral_le_integral (s := Set.Ioc ε 1) hint
    (.of_forall fun s ↦ inv_nonneg.mpr (mul_self_nonneg s))
  rw [hftc] at hle; linarith [le_max_right (2 : ℝ) (M + 2)]

/-- When `w.re = 0`, `cauchyKernel w` does not generate a Gabor frame for any `(α, β)`. -/
theorem not_isGaborFrame_cauchyKernel_of_re_eq_zero {w : ℂ} (hw : w.re = 0) (α β : ℝ) :
    ¬ IsGaborFrame (cauchyKernel w) α β :=
  fun hf ↦ not_memLp_two_cauchyKernel_of_re_eq_zero hw hf.memLp_two

/-! ### 2. Exact Fourier transforms -/

/-- One-sided exponential spectrum `2π i exp(2π w ξ) 1_{(-∞, 0)}(ξ)` of `(t - i w)⁻¹` (`w > 0`). -/
def oneSidedExpNeg (w : ℝ) (ξ : ℝ) : ℂ :=
  if ξ < 0 then 2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * w * ξ) else 0
theorem oneSidedExpNeg_def (w : ℝ) : oneSidedExpNeg w = fun ξ : ℝ ↦
    if ξ < 0 then 2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * w * ξ) else 0 := by rfl
@[simp, grind =] theorem oneSidedExpNeg_apply (w : ℝ) (ξ : ℝ) : oneSidedExpNeg w ξ =
    if ξ < 0 then 2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * w * ξ) else 0 := by rfl

/-- One-sided exponential spectrum `-2π i exp(-2π w ξ) 1_{(0, ∞)}(ξ)` of `(t + i w)⁻¹` (`w > 0`). -/
def oneSidedExpPos (w : ℝ) (ξ : ℝ) : ℂ :=
  if 0 < ξ then -2 * Real.pi * Complex.I * Complex.exp (-2 * Real.pi * w * ξ) else 0
theorem oneSidedExpPos_def (w : ℝ) : oneSidedExpPos w = fun ξ : ℝ ↦
    if 0 < ξ then -2 * Real.pi * Complex.I * Complex.exp (-2 * Real.pi * w * ξ) else 0 := by rfl
@[simp, grind =] theorem oneSidedExpPos_apply (w : ℝ) (ξ : ℝ) : oneSidedExpPos w ξ =
    if 0 < ξ then -2 * Real.pi * Complex.I * Complex.exp (-2 * Real.pi * w * ξ) else 0 := by rfl

private lemma coeFn_fourierTransform_toLp_of_fourierInv_eq {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℝ)) (hg₁ : Integrable g (volume : Measure ℝ))
    (hg₂ : MemLp g 2 (volume : Measure ℝ)) (hinv : ∀ x : ℝ, 𝓕⁻ g x = f x) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hf.toLp f)) : ℝ → ℂ) =ᵐ[volume] g := by
  let v : Lp ℂ 2 (volume : Measure ℝ) := hg₂.toLp g
  have hae : (⇑(𝓕⁻ v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕⁻ v : Lp ℂ 2 (volume : Measure ℝ))
      hg₁.continuous_fourierInv.locallyIntegrable fun φ ↦ by
        rw [← Lp.fourierInv_toTemperedDistribution_eq]
        exact Lp.fourierInv_toTemperedDistribution_apply v hg₁ hg₂.coeFn_toLp φ
  have hu : (Lp.fourierTransformₗᵢ ℝ ℂ).symm v = hf.toLp f :=
    Lp.ext (hae.trans ((Filter.EventuallyEq.of_eq (funext hinv)).trans hf.coeFn_toLp.symm))
  rw [← hu, LinearIsometryEquiv.apply_symm_apply]; exact hg₂.coeFn_toLp

private lemma oneSidedExpNeg_eq_indicator (w : ℝ) :
    oneSidedExpNeg w = Set.indicator (Set.Iio (0 : ℝ))
      (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * w * ξ)) :=
  funext fun ξ ↦ by simp [oneSidedExpNeg_apply, Set.indicator_apply]

private lemma oneSidedExpPos_eq_neg_comp_neg (w : ℝ) :
    oneSidedExpPos w = fun ξ : ℝ ↦ -oneSidedExpNeg w (-ξ) := funext fun ξ ↦ by
  by_cases hξ : 0 < ξ
  · simp only [oneSidedExpPos_apply, hξ, ↓reduceIte, oneSidedExpNeg_apply, neg_lt_zero.mpr hξ]
    push_cast; ring_nf
  · simp [oneSidedExpPos_apply, hξ, oneSidedExpNeg_apply,
      not_lt.mpr (neg_nonneg.mpr (not_lt.mp hξ))]

/-- For `0 < w`, `oneSidedExpNeg w` is Lebesgue integrable on `ℝ`. -/
theorem integrable_oneSidedExpNeg {w : ℝ} (hw : 0 < w) :
    Integrable (oneSidedExpNeg w) (volume : Measure ℝ) := by
  rw [oneSidedExpNeg_eq_indicator, integrable_indicator_iff measurableSet_Iio]
  have hint : Integrable (fun ξ : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * w : ℝ) : ℂ) * ξ)) (volume.restrict (Set.Iic 0)) :=
    (integrableOn_exp_mul_complex_Iic (a := ((2 * Real.pi * w : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity) 0).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  rw [← Measure.restrict_congr_set Iio_ae_eq_Iic] at hint
  exact hint.congr (Filter.EventuallyEq.of_eq (funext fun ξ ↦ by push_cast; rfl))

/-- For `0 < w`, `oneSidedExpNeg w` lies in `L²(ℝ, ℂ)`. -/
theorem memLp_two_oneSidedExpNeg {w : ℝ} (hw : 0 < w) :
    MemLp (oneSidedExpNeg w) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm (integrable_oneSidedExpNeg hw).aestronglyMeasurable]
  have heq : (fun ξ : ℝ ↦ ‖oneSidedExpNeg w ξ‖ ^ 2) = Set.indicator (Set.Iio (0 : ℝ))
      (fun ξ : ℝ ↦ (4 * Real.pi ^ 2) * Real.exp ((4 * Real.pi * w) * ξ)) := by
    ext ξ; by_cases hξ : ξ < 0
    · simp only [oneSidedExpNeg_apply, hξ, ↓reduceIte, Set.indicator_of_mem (Set.mem_Iio.mpr hξ),
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
      rw [show 2 * (Real.pi : ℂ) * (w : ℂ) * (ξ : ℂ) = ((2 * Real.pi * w * ξ : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_exp_ofReal, mul_pow, ← Real.exp_nat_mul]; ring_nf
    · simp [oneSidedExpNeg_apply, hξ]
  rw [heq, integrable_indicator_iff measurableSet_Iio]
  change Integrable _ (volume.restrict (Set.Iio 0)); rw [Measure.restrict_congr_set Iio_ae_eq_Iic]
  exact (integrableOn_exp_mul_Iic (by positivity : 0 < 4 * Real.pi * w) 0).const_mul _

/-- Inverse Fourier transform of `oneSidedExpNeg w` (`0 < w`) equals `cauchyKernel (w : ℂ)`. -/
theorem fourierInv_oneSidedExpNeg {w : ℝ} (hw : 0 < w) (t : ℝ) :
    𝓕⁻ (oneSidedExpNeg w) t = cauchyKernel (w : ℂ) t := by
  let a : ℂ := 2 * Real.pi * ((w : ℂ) + Complex.I * (t : ℂ))
  have ha_re : 0 < a.re := by simp [a, Real.pi_pos, hw]
  rw [Real.fourierInv_eq']
  have hcongr : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
        oneSidedExpNeg w ξ) = Set.indicator (Set.Iio (0 : ℝ))
        (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I) * Complex.exp (a * ξ)) := by
    ext ξ; by_cases hξ : ξ < 0
    · simp only [oneSidedExpNeg_apply, hξ, ↓reduceIte, Set.indicator_of_mem (Set.mem_Iio.mpr hξ),
        RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [← mul_assoc, mul_comm (Complex.exp _) (2 * (Real.pi : ℂ) * Complex.I), mul_assoc,
        ← Complex.exp_add]; congr 2; dsimp only [a]; push_cast; ring
    · simp [oneSidedExpNeg_apply, hξ]
  rw [hcongr, integral_indicator measurableSet_Iio, Measure.restrict_congr_set Iio_ae_eq_Iic,
    integral_const_mul, integral_exp_mul_complex_Iic ha_re 0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, cauchyKernel_apply]
  have hne1 := sub_I_mul_ne_zero (w := (w : ℂ)) (by simpa using hw.ne') t
  have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have ha_eq : a = (2 * (Real.pi : ℂ)) * (((t : ℂ) - Complex.I * (w : ℂ)) * Complex.I) := by
    dsimp only [a]; linear_combination 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I_sq
  rw [ha_eq, ← one_div ((t : ℂ) - _)]; field_simp [hne1, hpi, Complex.I_ne_zero]

/-- On `L²(ℝ, ℂ)`, `Lp.fourierTransformₗᵢ` maps `cauchyKernelLp (w : ℂ)` (`0 < w`) a.e. to
`oneSidedExpNeg w`. -/
theorem coeFn_fourier_cauchyKernelLp {w : ℝ} (hw : 0 < w) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (cauchyKernelLp (w : ℂ) hw.ne')) : ℝ → ℂ) =ᵐ[volume]
      oneSidedExpNeg w :=
  coeFn_fourierTransform_toLp_of_fourierInv_eq (memLp_two_cauchyKernel hw.ne')
    (integrable_oneSidedExpNeg hw) (memLp_two_oneSidedExpNeg hw) (fourierInv_oneSidedExpNeg hw)

/-- For `0 < w`, `oneSidedExpPos w` is Lebesgue integrable on `ℝ`. -/
theorem integrable_oneSidedExpPos {w : ℝ} (hw : 0 < w) :
    Integrable (oneSidedExpPos w) (volume : Measure ℝ) := by
  rw [oneSidedExpPos_eq_neg_comp_neg]; exact (integrable_oneSidedExpNeg hw).comp_neg.neg

/-- For `0 < w`, `oneSidedExpPos w` lies in `L²(ℝ, ℂ)`. -/
theorem memLp_two_oneSidedExpPos {w : ℝ} (hw : 0 < w) :
    MemLp (oneSidedExpPos w) 2 (volume : Measure ℝ) := by
  rw [oneSidedExpPos_eq_neg_comp_neg]
  exact ((memLp_two_oneSidedExpNeg hw).comp_measurePreserving
    (Measure.measurePreserving_neg volume)).neg

/-- Inverse Fourier transform of `oneSidedExpPos w` (`0 < w`) equals `((t : ℂ) + i w)⁻¹`. -/
theorem fourierInv_oneSidedExpPos {w : ℝ} (hw : 0 < w) (t : ℝ) :
    𝓕⁻ (oneSidedExpPos w) t = ((t : ℂ) + Complex.I * w)⁻¹ := by
  have hneg : 𝓕⁻ (oneSidedExpPos w) t = -𝓕⁻ (oneSidedExpNeg w) (-t) := by
    rw [oneSidedExpPos_eq_neg_comp_neg, Real.fourierInv_eq', Real.fourierInv_eq',
      ← integral_neg_eq_self, ← integral_neg]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      simp only [neg_neg, RCLike.inner_apply, conj_trivial, smul_neg, neg_mul, mul_neg])
  rw [hneg, fourierInv_oneSidedExpNeg hw (-t), cauchyKernel_apply, Complex.ofReal_neg,
    show (-(t : ℂ) - Complex.I * (w : ℂ)) = -((t : ℂ) + Complex.I * (w : ℂ)) by ring,
    inv_neg, neg_neg]

/-- On `L²(ℝ, ℂ)`, `Lp.fourierTransformₗᵢ` maps `cauchyKernelLp (-w : ℂ)` (`0 < w`) a.e. to
`oneSidedExpPos w`. -/
theorem coeFn_fourier_cauchyKernelLp_neg {w : ℝ} (hw : 0 < w) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ
      (cauchyKernelLp (-w : ℂ) (neg_ne_zero.mpr hw.ne'))) : ℝ → ℂ) =ᵐ[volume]
      oneSidedExpPos w :=
  coeFn_fourierTransform_toLp_of_fourierInv_eq (memLp_two_cauchyKernel (neg_ne_zero.mpr hw.ne'))
    (integrable_oneSidedExpPos hw) (memLp_two_oneSidedExpPos hw) fun t ↦ by
      rw [fourierInv_oneSidedExpPos hw t, cauchyKernel_apply, mul_neg, sub_neg_eq_add]

/-- Shifted sine-quotient kernel `s ↦ sin ((π / α) * (s - i c)) / (s - i c)`. -/
def sinDivKernel (α c : ℝ) (s : ℝ) : ℂ :=
  Complex.sin ((Real.pi / α : ℝ) * (s - Complex.I * c)) / ((s : ℂ) - Complex.I * c)
theorem sinDivKernel_def (α c : ℝ) : sinDivKernel α c = fun s : ℝ ↦
    Complex.sin ((Real.pi / α : ℝ) * (s - Complex.I * c)) / ((s : ℂ) - Complex.I * c) := by rfl
@[simp, grind =] theorem sinDivKernel_apply (α c : ℝ) (s : ℝ) : sinDivKernel α c s =
    Complex.sin ((Real.pi / α : ℝ) * (s - Complex.I * c)) / ((s : ℂ) - Complex.I * c) := by rfl

/-- Continuity of `sinDivKernel α c` on `ℝ` for `c ≠ 0`. -/
theorem continuous_sinDivKernel {α c : ℝ} (hc : c ≠ 0) : Continuous (sinDivKernel α c) := by
  rw [sinDivKernel_def]
  exact Continuous.div (by fun_prop) (by fun_prop)
    (sub_I_mul_ne_zero (w := (c : ℂ)) (by simpa using hc))

/-- Square-integrability of `sinDivKernel α c` on `ℝ` for `c ≠ 0`. -/
theorem memLp_two_sinDivKernel {α c : ℝ} (hc : c ≠ 0) :
    MemLp (sinDivKernel α c) 2 (volume : Measure ℝ) := by
  have hc' : (c : ℂ).re ≠ 0 := by simpa using hc
  refine ((memLp_two_cauchyKernel hc').norm.const_mul
    (Real.cosh (-(Real.pi / α) * c))).mono' (continuous_sinDivKernel hc).aestronglyMeasurable
    (.of_forall fun s ↦ ?_)
  rw [sinDivKernel_apply, div_eq_mul_inv, norm_mul, ← cauchyKernel_apply]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have him : (((Real.pi / α : ℝ) : ℂ) * ((s : ℂ) - Complex.I * (c : ℂ))).im =
      -(Real.pi / α) * c := by simp [mul_sub]
  exact (Complex.norm_sin_le_cosh_im _).trans_eq (congrArg Real.cosh him)

/-- The `L²(ℝ, ℂ)` element represented by `sinDivKernel α c` for `c ≠ 0`. -/
def sinDivKernelLp (α c : ℝ) (hc : c ≠ 0) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_sinDivKernel hc).toLp (sinDivKernel α c)
theorem sinDivKernelLp_def (α c : ℝ) (hc : c ≠ 0) :
    sinDivKernelLp α c hc = (memLp_two_sinDivKernel hc).toLp (sinDivKernel α c) := by rfl

/-- Almost-everywhere evaluation of `sinDivKernelLp`. -/
theorem coeFn_sinDivKernelLp (α c : ℝ) (hc : c ≠ 0) :
    (⇑(sinDivKernelLp α c hc) : ℝ → ℂ) =ᵐ[volume] sinDivKernel α c :=
  (memLp_two_sinDivKernel hc).coeFn_toLp

/-- Inverse Fourier transform of `π exp(2π c ξ) 1_{[-(2α)⁻¹, (2α)⁻¹]}(ξ)` equals
`sinDivKernel α c` for `0 < α` and `c ≠ 0`. -/
theorem fourierInv_sinDivKernelSpectrum {α c : ℝ} (hα : 0 < α) (hc : c ≠ 0) (s : ℝ) :
    𝓕⁻ (Set.indicator (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹)
      (fun ξ ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * c * ξ))) s = sinDivKernel α c s := by
  let z : ℂ := (s : ℂ) - Complex.I * (c : ℂ)
  have hz : z ≠ 0 := sub_I_mul_ne_zero (w := (c : ℂ)) (by simpa using hc) s
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let k : ℂ := 2 * (Real.pi : ℂ) * Complex.I * z
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hz
  have hle : -(2 * α)⁻¹ ≤ (2 * α)⁻¹ := by linarith [inv_pos.mpr (mul_pos two_pos hα)]
  rw [Real.fourierInv_eq']
  have hcongr : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, s⟫_ℝ) * Complex.I) •
        Set.indicator (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹)
          (fun u ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * c * u)) ξ) =
      Set.indicator (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹)
        (fun ξ : ℝ ↦ (Real.pi : ℂ) * Complex.exp (k * ξ)) := by
    ext ξ; by_cases hξ : ξ ∈ Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹
    · simp only [Set.indicator_of_mem hξ, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [← mul_assoc, mul_comm (Complex.exp _) (Real.pi : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2; dsimp only [k, z]; push_cast
      linear_combination (2 * (Real.pi : ℂ) * (c : ℂ) * (ξ : ℂ)) * Complex.I_sq
    · simp only [Set.indicator_of_notMem hξ, smul_zero]
  rw [hcongr, integral_indicator measurableSet_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hk, sinDivKernel_apply]
  let θ : ℂ := ((Real.pi / α : ℝ) : ℂ) * z
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hkpos : k * (((2 * α)⁻¹ : ℝ) : ℂ) = θ * Complex.I := by
    dsimp only [k, θ]; push_cast; field_simp [hα0]
  have hkneg : k * ((-(2 * α)⁻¹ : ℝ) : ℂ) = -(θ * Complex.I) := by
    dsimp only [k, θ]; push_cast; field_simp [hα0]
  have hsin : Complex.sin (((Real.pi / α : ℝ) : ℂ) * ((s : ℂ) - Complex.I * (c : ℂ))) =
      (Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) * Complex.I / 2 := by
    change Complex.sin θ = _; rw [Complex.sin, neg_mul]
  rw [hkpos, hkneg, hsin, show ((s : ℂ) - Complex.I * (c : ℂ)) = z from rfl]
  dsimp only [k]; field_simp [hpi, Complex.I_ne_zero, hz]; simp only [Complex.I_sq]; ring

/-- On `L²(ℝ, ℂ)`, `Lp.fourierTransformₗᵢ` maps `sinDivKernelLp α c hc` (`0 < α`, `c ≠ 0`) a.e.
to `π exp(2π c ξ) 1_{[-(2α)⁻¹, (2α)⁻¹]}(ξ)`. -/
theorem coeFn_fourier_sinDivKernelLp {α c : ℝ} (hα : 0 < α) (hc : c ≠ 0) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (sinDivKernelLp α c hc)) : ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹)
        (fun ξ ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * c * ξ)) := by
  let S : Set ℝ := Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹
  let g : ℝ → ℂ := Set.indicator S (fun ξ ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * c * ξ))
  have hS_fin : Fact (volume S < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let M : ℝ := Real.pi * Real.exp (2 * Real.pi * |c| * (2 * α)⁻¹)
  have hM : ∀ ξ ∈ S, ‖(Real.pi : ℂ) * Complex.exp (2 * Real.pi * c * ξ)‖ ≤ M := fun ξ hξ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      show 2 * (Real.pi : ℂ) * (c : ℂ) * (ξ : ℂ) = ((2 * Real.pi * c * ξ : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_exp_ofReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) Real.pi_pos.le
    have hξ_abs : |ξ| ≤ (2 * α)⁻¹ := abs_le.mpr hξ
    calc 2 * Real.pi * c * ξ ≤ |2 * Real.pi * c * ξ| := le_abs_self _
      _ = 2 * Real.pi * |c| * |ξ| := by
          rw [abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      _ ≤ 2 * Real.pi * |c| * (2 * α)⁻¹ := by gcongr
  have hcont : Continuous (fun ξ : ℝ ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * c * ξ)) := by
    fun_prop
  have hg₁ : Integrable g volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (integrable_const M).mono' hcont.aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Icc).mono hM)
  have hg₂ : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (hcont.aestronglyMeasurable.indicator measurableSet_Icc)]
    have hsq_ind : (fun ξ : ℝ ↦ ‖g ξ‖ ^ 2) = Set.indicator S
        (fun ξ ↦ ‖(Real.pi : ℂ) * Complex.exp (2 * Real.pi * c * ξ)‖ ^ 2) :=
      funext fun ξ ↦ by by_cases hξ : ξ ∈ S <;> simp [g, hξ]
    rw [hsq_ind, integrable_indicator_iff measurableSet_Icc]
    exact (integrable_const (M ^ 2)).mono' (hcont.norm.pow 2).aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Icc).mono fun ξ hξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hM ξ hξ) 2)
  exact coeFn_fourierTransform_toLp_of_fourierInv_eq (memLp_two_sinDivKernel hc) hg₁ hg₂
    (fourierInv_sinDivKernelSpectrum hα hc)

/-! ### 3. Symmetry reductions (`w ∈ ℂ \ iℝ` to `|w.re| > 0`) and lattice scaling -/

private lemma cauchyKernel_eq_translateFun_re (w : ℂ) :
    cauchyKernel w = translateFun (-w.im) (cauchyKernel (w.re : ℂ)) := by
  ext t; rw [cauchyKernel_apply, translateFun_apply, cauchyKernel_apply, sub_neg_eq_add]; congr 1
  calc (t : ℂ) - Complex.I * w = (t : ℂ) - Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im]
    _ = ((t + w.im : ℝ) : ℂ) - Complex.I * (w.re : ℂ) := by
        push_cast; linear_combination -(w.im : ℂ) * Complex.I_sq

private lemma cauchyKernel_neg_ofReal_eq_star (u : ℝ) :
    cauchyKernel ((-u : ℝ) : ℂ) = fun t ↦ star (cauchyKernel (u : ℂ) t) :=
  funext fun t ↦ by simp [cauchyKernel_apply, sub_eq_add_neg]

/-- Symmetry reduction: for `w.re ≠ 0`, `cauchyKernel w` generates a Gabor frame at `(α, β)` iff
`cauchyKernel (↑|w.re| : ℂ)` does. -/
theorem isGaborFrame_cauchyKernel_iff_abs_re {w : ℂ} (hw : w.re ≠ 0) (α β : ℝ) :
    IsGaborFrame (cauchyKernel w) α β ↔ IsGaborFrame (cauchyKernel (↑|w.re| : ℂ)) α β := by
  rw [cauchyKernel_eq_translateFun_re w, isGaborFrame_translateFun_iff]
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · rw [abs_of_neg hneg, cauchyKernel_neg_ofReal_eq_star, isGaborFrame_star_iff]
  · rw [abs_of_pos hpos]

/-- Symmetry invariance of the optimal lower frame bound under `w ↦ |w.re|` (`w.re ≠ 0`). -/
theorem lowerFrameBound_cauchyKernel_eq_abs_re {w : ℂ} (hw : w.re ≠ 0) (α β : ℝ) :
    lowerFrameBound (cauchyKernel w) α β = lowerFrameBound (cauchyKernel (↑|w.re| : ℂ)) α β := by
  rw [cauchyKernel_eq_translateFun_re w, lowerFrameBound_translateFun]
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · rw [abs_of_neg hneg, cauchyKernel_neg_ofReal_eq_star, lowerFrameBound_star]
  · rw [abs_of_pos hpos]

/-- Symmetry invariance of the optimal upper frame bound under `w ↦ |w.re|` (`w.re ≠ 0`). -/
theorem upperFrameBound_cauchyKernel_eq_abs_re {w : ℂ} (hw : w.re ≠ 0) (α β : ℝ) :
    upperFrameBound (cauchyKernel w) α β = upperFrameBound (cauchyKernel (↑|w.re| : ℂ)) α β := by
  rw [cauchyKernel_eq_translateFun_re w, upperFrameBound_translateFun]
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · rw [abs_of_neg hneg, cauchyKernel_neg_ofReal_eq_star, upperFrameBound_star]
  · rw [abs_of_pos hpos]

private lemma cauchyKernel_comp_div_eq {β : ℝ} (hβ : β ≠ 0) (u : ℝ) :
    (fun x : ℝ ↦ cauchyKernel (u : ℂ) (x / β)) =
      fun x : ℝ ↦ (β : ℂ) * cauchyKernel ((β * u : ℝ) : ℂ) x := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  ext x; rw [cauchyKernel_apply, cauchyKernel_apply]; push_cast
  rw [show (x : ℂ) / (β : ℂ) - Complex.I * (u : ℂ) =
      ((x : ℂ) - Complex.I * ((β : ℂ) * (u : ℂ))) / (β : ℂ) by field_simp [hβc], inv_div,
    div_eq_mul_inv]

/-- Normalization equivalence reducing `(α, β; w)` to `(α * β, 1; β * |w.re|)` for `0 < β` and
`w.re ≠ 0`. -/
theorem isGaborFrame_cauchyKernel_iff_norm {w : ℂ} {β : ℝ} (hw : w.re ≠ 0) (hβ : 0 < β)
    (α : ℝ) :
    IsGaborFrame (cauchyKernel w) α β ↔
      IsGaborFrame (cauchyKernel ((β * |w.re| : ℝ) : ℂ)) (α * β) 1 := by
  rw [isGaborFrame_cauchyKernel_iff_abs_re hw, isGaborFrame_comp_div_iff hβ,
    cauchyKernel_comp_div_eq hβ.ne',
    isGaborFrame_const_mul_iff (Complex.ofReal_ne_zero.mpr hβ.ne')]

/-- Scaling law `A(α, β; w) = β A(α β, 1; β |w.re|)` for the optimal lower frame bound. -/
theorem lowerFrameBound_cauchyKernel_mul_one {w : ℂ} {β : ℝ} (hw : w.re ≠ 0) (hβ : 0 < β)
    (α : ℝ) :
    lowerFrameBound (cauchyKernel w) α β =
      β * lowerFrameBound (cauchyKernel ((β * |w.re| : ℝ) : ℂ)) (α * β) 1 := by
  rw [lowerFrameBound_cauchyKernel_eq_abs_re hw, lowerFrameBound_comp_div hβ,
    cauchyKernel_comp_div_eq hβ.ne',
    lowerFrameBound_const_mul (Complex.ofReal_ne_zero.mpr hβ.ne'), Complex.norm_real,
    Real.norm_of_nonneg hβ.le, ← mul_assoc]
  congr 1; field_simp [hβ.ne']

/-- Scaling law `B(α, β; w) = β B(α β, 1; β |w.re|)` for the optimal upper frame bound. -/
theorem upperFrameBound_cauchyKernel_mul_one {w : ℂ} {β : ℝ} (hw : w.re ≠ 0) (hβ : 0 < β)
    (α : ℝ) :
    upperFrameBound (cauchyKernel w) α β =
      β * upperFrameBound (cauchyKernel ((β * |w.re| : ℝ) : ℂ)) (α * β) 1 := by
  rw [upperFrameBound_cauchyKernel_eq_abs_re hw, upperFrameBound_comp_div hβ,
    cauchyKernel_comp_div_eq hβ.ne',
    upperFrameBound_const_mul (Complex.ofReal_ne_zero.mpr hβ.ne'), Complex.norm_real,
    Real.norm_of_nonneg hβ.le, ← mul_assoc]
  congr 1; field_simp [hβ.ne']

/-! ### 4. Critical hyperbola `α * β = 1` Zak transform and sharp frame constants -/

/-- Closed-form regularized `α`-scaled Zak transform of `cauchyKernel (w : ℂ)` (`0 < α`, `0 < w`)
on the fundamental rectangle `[0, α] × [0, α⁻¹]`. -/
def cauchyZakReg (α w : ℝ) (t ω : ℝ) : ℂ :=
  (-2 * Real.pi * Complex.I / α) * Complex.exp (2 * Real.pi * Complex.I * t * ω) *
    Complex.exp (2 * Real.pi * ω * w) /
    (1 - Complex.exp (2 * Real.pi * Complex.I * t / α) * Complex.exp (2 * Real.pi * w / α))
theorem cauchyZakReg_def (α w : ℝ) (t ω : ℝ) : cauchyZakReg α w t ω =
    (-2 * Real.pi * Complex.I / α) * Complex.exp (2 * Real.pi * Complex.I * t * ω) *
      Complex.exp (2 * Real.pi * ω * w) /
      (1 - Complex.exp (2 * Real.pi * Complex.I * t / α) *
        Complex.exp (2 * Real.pi * w / α)) := by rfl
@[simp, grind =] theorem cauchyZakReg_apply (α w : ℝ) (t ω : ℝ) : cauchyZakReg α w t ω =
    (-2 * Real.pi * Complex.I / α) * Complex.exp (2 * Real.pi * Complex.I * t * ω) *
      Complex.exp (2 * Real.pi * ω * w) /
      (1 - Complex.exp (2 * Real.pi * Complex.I * t / α) *
        Complex.exp (2 * Real.pi * w / α)) := by rfl

private lemma norm_exp_two_pi_I_div (t α : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (α : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) / (α : ℂ) =
      ((2 * Real.pi * t / α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_two_pi_I_prod (t ω : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ω : ℂ) =
      ((2 * Real.pi * t * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma cauchyZakReg_denom_ne_zero {α w : ℝ} (hα : 0 < α) (hw : 0 < w) (t : ℝ) :
    1 - Complex.exp (2 * Real.pi * Complex.I * t / α) *
      Complex.exp (2 * Real.pi * w / α) ≠ 0 := by
  intro h0
  have hn := congrArg (‖·‖) (sub_eq_zero.mp h0).symm
  rw [norm_mul, norm_exp_two_pi_I_div, one_mul,
    show 2 * (Real.pi : ℂ) * (w : ℂ) / (α : ℂ) = ((2 * Real.pi * w / α : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_exp_ofReal, norm_one] at hn
  exact (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * w / α)).ne' hn

private lemma continuous_cauchyZakReg {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    Continuous (fun p : ℝ × ℝ ↦ cauchyZakReg α w p.1 p.2) := by
  simp only [cauchyZakReg_apply]
  exact Continuous.div (by fun_prop) (by fun_prop) fun p ↦ cauchyZakReg_denom_ne_zero hα hw p.1

/-- For `0 < α` and `0 < w`, `cauchyZakReg α w` is continuous on `[0, α] × [0, α⁻¹]`. -/
theorem continuousOn_cauchyZakReg {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    ContinuousOn (fun p : ℝ × ℝ ↦ cauchyZakReg α w p.1 p.2)
      (Set.Icc 0 α ×ˢ Set.Icc 0 α⁻¹) :=
  (continuous_cauchyZakReg hα hw).continuousOn

private lemma isFiniteMeasure_rect (α : ℝ) : IsFiniteMeasure (rectMeasure α) := by
  have h1 : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) α)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have h2 : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) α⁻¹)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  rw [rectMeasure_def]; infer_instance

private lemma ae_mem_Ico_rectMeasure (α : ℝ) :
    ∀ᵐ p ∂(rectMeasure α), p ∈ Set.Ico (0 : ℝ) α ×ˢ Set.Ico (0 : ℝ) α⁻¹ := by
  rw [rectMeasure_def, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)

private lemma memLp_of_continuous_rectMeasure {α : ℝ} (hα : 0 < α) {F : ℝ × ℝ → ℂ}
    (hF : Continuous F) (p : ℝ≥0∞) : MemLp F p (rectMeasure α) := by
  have := isFiniteMeasure_rect α
  have hne : (Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hα.le⟩, ⟨le_rfl, (inv_pos.mpr hα).le⟩⟩
  obtain ⟨q, _, hq⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hF.norm.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable ‖F q‖
    ((ae_mem_Ico_rectMeasure α).mono fun u hu ↦ hq ⟨Ico_subset_Icc_self hu.1,
      Ico_subset_Icc_self hu.2⟩)

private lemma integral_cauchyZakReg_freq {α w : ℝ} (hα : 0 < α) (hw : 0 < w) (k : ℤ) (t : ℝ) :
    ∫ ω in Set.Ico (0 : ℝ) α⁻¹,
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ) * (ω : ℂ)) *
        cauchyZakReg α w t ω ∂volume =
      (α⁻¹ : ℂ) * cauchyKernel (w : ℂ) (t + α * k) := by
  let c : ℂ := 2 * Real.pi * ((w : ℂ) + Complex.I * ((t + α * k : ℝ) : ℂ))
  have hc_re : 0 < c.re := by simp [c, Real.pi_pos, hw]
  have hc : c ≠ 0 := fun h0 ↦ hc_re.ne' (by simp [h0])
  have hden := cauchyZakReg_denom_ne_zero hα hw t
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcongr : (fun ω : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ) * (ω : ℂ)) *
          cauchyZakReg α w t ω) =
      fun ω : ℝ ↦ ((-2 * Real.pi * Complex.I / (α : ℂ)) /
        (1 - Complex.exp (2 * Real.pi * Complex.I * t / α) *
          Complex.exp (2 * Real.pi * w / α))) * Complex.exp (c * ω) := funext fun ω ↦ by
    rw [cauchyZakReg_apply]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ) * (ω : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) *
        Complex.exp (2 * Real.pi * (ω : ℂ) * (w : ℂ)) = Complex.exp (c * ω) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [c]; push_cast; ring
    calc _ = (-2 * (Real.pi : ℂ) * Complex.I / (α : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ) * (ω : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) *
            Complex.exp (2 * Real.pi * (ω : ℂ) * (w : ℂ))) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * t / α) *
            Complex.exp (2 * Real.pi * w / α)) := by ring
      _ = _ := by rw [hexp, mul_div_right_comm]
  rw [hcongr, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (inv_pos.mpr hα).le, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hexp_inv : Complex.exp (c * ((α⁻¹ : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (α : ℂ)) *
        Complex.exp (2 * Real.pi * (w : ℂ) / (α : ℂ)) := by
    have hsplit : c * ((α⁻¹ : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I * (t : ℂ) / (α : ℂ) + 2 * Real.pi * (w : ℂ) / (α : ℂ)) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]; push_cast; field_simp [hαc]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
  have hc_eq : c = (2 * (Real.pi : ℂ)) *
      ((((t + α * k : ℝ) : ℂ) - Complex.I * (w : ℂ)) * Complex.I) := by
    dsimp only [c]; linear_combination 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I_sq
  have hne_tk := sub_I_mul_ne_zero (w := (w : ℂ)) (by simpa using hw.ne') (t + α * k)
  rw [hexp_inv, cauchyKernel_apply, hc_eq, ← one_div (α : ℂ),
    ← one_div (((t + α * k : ℝ) : ℂ) - _)]
  field_simp [hden, hαc, hpi, hne_tk, Complex.I_ne_zero]; ring

private lemma exists_zakRectFrame {α : ℝ} (hα : 0 < α) :
    ∃ (e : ℤ × ℤ → Lp ℂ 2 (rectMeasure α)) (A B : ℝ),
      InnerProductSpace.IsHilbertFrame ℂ e A B ∧
      (∀ k m : ℤ, (⇑(e (k, m)) : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α]
        fun p ↦ Complex.exp (2 * Real.pi * Complex.I * (α⁻¹ * m * p.1 - α * k * p.2))) ∧
      (∀ (w : ℝ) (hw : 0 < w) (k m : ℤ),
        ⟪e (k, m), zakTransformScaledLp α hα (cauchyKernelLp (w : ℂ) hw.ne')⟫_ℂ =
          ((Real.sqrt α)⁻¹ : ℂ) * ∫ t in Set.Ico (0 : ℝ) α,
            Complex.exp (-(2 * Real.pi * Complex.I * (α⁻¹ : ℂ) * (m : ℂ) * (t : ℂ))) *
              cauchyKernel (w : ℂ) (t + α * k) ∂volume) := by
  let b₀ : ℝ → ℂ := fun x ↦
    ((Real.sqrt α)⁻¹ : ℂ) * Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) (x / α)
  have hb₀_W : MemWienerShiftSpace b₀ :=
    (memWienerShiftSpace_indicator_Ico.comp_div hα.ne').const_mul ((Real.sqrt α)⁻¹ : ℂ)
  have hsqrt_ne : ((Real.sqrt α)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne')
  have hb₀_frame : IsGaborFrame b₀ α α⁻¹ := by
    rw [isGaborFrame_const_mul_iff hsqrt_ne]
    have hd := isGaborFrame_comp_mul_iff (inv_ne_zero hα.ne')
      (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) α α⁻¹
    simp only [inv_mul_eq_div, inv_mul_cancel₀ hα.ne', div_inv_eq_mul] at hd
    exact hd.mpr isGaborFrame_indicator_Ico_one_one
  obtain ⟨hb₀_mem, hb₀_frameLp⟩ := isGaborFrame_iff.mp hb₀_frame
  obtain ⟨A, B, hframe⟩ := isGaborFrameLp_iff.mp hb₀_frameLp
  rw [MemLp.toLp_congr hb₀_mem hb₀_W.memLp_two .rfl] at hframe
  let e : ℤ × ℤ → Lp ℂ 2 (rectMeasure α) := fun km ↦
    zakTransformScaledLp α hα (gaborSystemLp (hb₀_W.memLp_two.toLp b₀) α α⁻¹ km)
  have hb₀_zak_one :
      (⇑(zakTransformScaledLp α hα (hb₀_W.memLp_two.toLp b₀)) : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α]
        fun _ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_zakTransformScaledLp_toLp hα hb₀_W, ae_mem_Ico_rectMeasure α] with p hp hm
    have hdiv_mem : p.1 / α ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg hm.1.1 hα.le, (div_lt_one hα).mpr hm.1.2⟩
    have hb₀_mul : (fun y : ℝ ↦ b₀ (α * y)) = fun y : ℝ ↦ ((Real.sqrt α)⁻¹ : ℂ) *
        Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) y :=
      funext fun y ↦ by simp [b₀, mul_div_cancel_left₀ y hα.ne']
    rw [hp, zakTransformScaled_eq_zakTransform hα.ne', hb₀_mul, zakTransform_const_mul,
      zakTransform_indicator_Ico hdiv_mem, mul_one, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne')]
  refine ⟨e, A, B,
    (InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff (zakTransformScaledLp α hα)).mpr
      hframe,
    fun k m ↦ ?_, fun w hw k m ↦ ?_⟩
  · filter_upwards [coeFn_zakTransformScaledLp_timeFreqShiftLp hα k m (hb₀_W.memLp_two.toLp b₀),
      hb₀_zak_one] with p hp h1
    dsimp only [e]; rw [gaborSystemLp_apply, hp, h1, mul_one]
  · dsimp only [e]
    rw [(zakTransformScaledLp α hα).inner_map_map, gaborSystemLp_apply, L2.inner_def]
    have hpre : (fun t : ℝ ↦ t + α * (k : ℝ)) ⁻¹' Set.Ico (α * (k : ℝ)) (α * ((k : ℝ) + 1)) =
        Set.Ico (0 : ℝ) α := Set.ext fun t ↦ by
      simp only [mem_preimage, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hind : ∫ x : ℝ, ⟪(timeFreqShiftLp (α * k) (α⁻¹ * m) (hb₀_W.memLp_two.toLp b₀)) x,
          (cauchyKernelLp (w : ℂ) hw.ne') x⟫_ℂ ∂volume =
        ∫ x in Set.Ico (α * (k : ℝ)) (α * ((k : ℝ) + 1)), ((Real.sqrt α)⁻¹ : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (α⁻¹ : ℂ) * (m : ℂ) * (x : ℂ))) *
          cauchyKernel (w : ℂ) x ∂volume := by
      rw [← integral_indicator measurableSet_Ico]; refine integral_congr_ae ?_
      filter_upwards [coeFn_timeFreqShiftLp_toLp (α * k) (α⁻¹ * m) hb₀_W.memLp_two,
        coeFn_cauchyKernelLp (w : ℂ) hw.ne'] with x hx1 hx2
      rw [RCLike.inner_apply, hx1, hx2, timeFreqShiftFun_apply]
      have hmem_iff : (x - α * (k : ℝ)) / α ∈ Set.Ico (0 : ℝ) 1 ↔
          x ∈ Set.Ico (α * (k : ℝ)) (α * ((k : ℝ) + 1)) := by
        simp only [mem_Ico, le_div_iff₀ hα, div_lt_iff₀ hα, zero_mul, one_mul]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      by_cases hx : x ∈ Set.Ico (α * (k : ℝ)) (α * ((k : ℝ) + 1))
      · simp only [b₀, Set.indicator_of_mem hx, Set.indicator_of_mem (hmem_iff.mpr hx), mul_one,
          map_mul, ← Complex.exp_conj, Complex.conj_inv, Complex.conj_ofReal]
        rw [mul_comm (cauchyKernel _ _), mul_comm (Complex.exp _)]
        congr 2; congr 1; simp only [Complex.conj_I, map_ofNat]; push_cast; ring
      · simp [b₀, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem_iff.mp hx)]
    rw [hind, ← (measurePreserving_add_right volume (α * (k : ℝ))).setIntegral_preimage_emb
      (measurableEmbedding_addRight (α * (k : ℝ))), hpre, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
    rw [mul_assoc]; congr 2
    have hsplit : -(2 * (Real.pi : ℂ) * Complex.I * (α⁻¹ : ℂ) * (m : ℂ) *
        ((t + α * (k : ℝ) : ℝ) : ℂ)) =
        -(2 * Real.pi * Complex.I * (α⁻¹ : ℂ) * (m : ℂ) * (t : ℂ)) +
          ((-(m * k) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      push_cast; field_simp [hαc]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- On `[0, α) × [0, α⁻¹)`, the unitary scaled Zak transform `zakTransformScaledLp α hα` of
`cauchyKernelLp (w : ℂ) hw.ne'` (`0 < α`, `0 < w`) agrees almost everywhere with
`√α * cauchyZakReg α w`. -/
theorem coeFn_zakTransformScaledLp_cauchyKernelLp {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    (⇑(zakTransformScaledLp α hα (cauchyKernelLp (w : ℂ) hw.ne')) : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α]
      fun p ↦ (Real.sqrt α : ℂ) * cauchyZakReg α w p.1 p.2 := by
  let Z_fun : ℝ × ℝ → ℂ := fun p ↦ (Real.sqrt α : ℂ) * cauchyZakReg α w p.1 p.2
  have hZ_memLp : MemLp Z_fun 2 (rectMeasure α) :=
    memLp_of_continuous_rectMeasure hα (continuous_const.mul (continuous_cauchyZakReg hα hw)) 2
  let Z_lp : Lp ℂ 2 (rectMeasure α) := hZ_memLp.toLp Z_fun
  obtain ⟨e, _, _, he_frame, he_ae, he_inner⟩ := exists_zakRectFrame hα
  suffices hEq : zakTransformScaledLp α hα (cauchyKernelLp (w : ℂ) hw.ne') = Z_lp by
    rw [hEq]; exact hZ_memLp.coeFn_toLp
  refine sub_eq_zero.mp (he_frame.eq_zero_of_forall_inner_eq_zero fun ⟨k, m⟩ ↦ ?_)
  rw [inner_sub_right, sub_eq_zero, he_inner w hw k m]; symm; rw [L2.inner_def]
  let F : ℝ × ℝ → ℂ := fun p ↦ (Real.sqrt α : ℂ) *
    (Complex.exp (-(2 * Real.pi * Complex.I * (α⁻¹ : ℂ) * (m : ℂ) * (p.1 : ℂ))) *
      (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ) * (p.2 : ℂ)) *
        cauchyZakReg α w p.1 p.2))
  have hF_congr : ∫ p : ℝ × ℝ, ⟪e (k, m) p, Z_lp p⟫_ℂ ∂(rectMeasure α) =
      ∫ p : ℝ × ℝ, F p ∂(rectMeasure α) := by
    refine integral_congr_ae ?_
    filter_upwards [he_ae k m, hZ_memLp.coeFn_toLp] with p hp1 hp2
    rw [RCLike.inner_apply, hp1, hp2, ← Complex.exp_conj]; dsimp only [Z_fun, F]
    have hexp : Complex.exp ((starRingEnd ℂ)
        (2 * Real.pi * Complex.I * (((α⁻¹ : ℝ) : ℂ) * (m : ℂ) * (p.1 : ℂ) -
          (α : ℂ) * (k : ℂ) * (p.2 : ℂ)))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (α⁻¹ : ℂ) * (m : ℂ) * (p.1 : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ) * (p.2 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      simp only [Complex.ofReal_inv, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I,
        map_ofNat, map_inv₀, map_intCast]; ring
    rw [hexp]; ring
  have hc1 : Continuous (fun p : ℝ × ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (α⁻¹ : ℂ) * (m : ℂ) * (p.1 : ℂ)))) := by fun_prop
  have hc2 : Continuous (fun p : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ) * (p.2 : ℂ))) := by fun_prop
  have hF_int : Integrable F (rectMeasure α) := by
    have := isFiniteMeasure_rect α
    exact (memLp_of_continuous_rectMeasure hα
      (continuous_const.mul (hc1.mul (hc2.mul (continuous_cauchyZakReg hα hw)))) 2).integrable
      one_le_two
  rw [hF_congr, rectMeasure_def]; rw [rectMeasure_def] at hF_int; rw [integral_prod F hF_int]
  have hinner_eq : ∀ t : ℝ, ∫ ω in Set.Ico (0 : ℝ) α⁻¹, F (t, ω) ∂volume =
      ((Real.sqrt α : ℂ) * ((α⁻¹ : ℝ) : ℂ)) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (α⁻¹ : ℂ) * (m : ℂ) * (t : ℂ))) *
          cauchyKernel (w : ℂ) (t + α * k)) := fun t ↦ by
    dsimp only [F]
    rw [integral_const_mul, integral_const_mul, integral_cauchyZakReg_freq hα hw k t,
      Complex.ofReal_inv]; ring
  simp_rw [hinner_eq]; rw [integral_const_mul]; congr 1
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, show Real.sqrt α * α⁻¹ = (Real.sqrt α)⁻¹ by
    nth_rw 2 [← Real.mul_self_sqrt hα.le]; field_simp [hsqrt_pos.ne']]

private def cauchyZakModulus (α w : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * Real.pi / Real.sqrt α) * Real.exp (2 * Real.pi * p.2 * w) /
    ‖1 - Complex.exp (2 * Real.pi * Complex.I * p.1 / α) *
      Complex.exp (2 * Real.pi * w / α)‖

private lemma norm_sqrt_mul_cauchyZakReg {α w : ℝ} (hα : 0 < α) (p : ℝ × ℝ) :
    ‖(Real.sqrt α : ℂ) * cauchyZakReg α w p.1 p.2‖ = cauchyZakModulus α w p := by
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [cauchyZakReg_apply, cauchyZakModulus, norm_mul, norm_div, norm_mul, norm_mul,
    norm_exp_two_pi_I_prod, mul_one,
    show 2 * (Real.pi : ℂ) * (p.2 : ℂ) * (w : ℂ) = ((2 * Real.pi * p.2 * w : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.norm_exp_ofReal, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, norm_div,
    norm_mul, neg_mul, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hα.le, mul_div_assoc', ← mul_assoc]
  congr 2; nth_rw 2 [← Real.mul_self_sqrt hα.le]; field_simp [hsqrt_pos.ne']

private lemma continuousOn_cauchyZakModulus {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    ContinuousOn (cauchyZakModulus α w) (Set.Icc 0 α ×ˢ Set.Icc 0 α⁻¹) := by
  rw [show cauchyZakModulus α w = fun p ↦ ‖(Real.sqrt α : ℂ) * cauchyZakReg α w p.1 p.2‖ from
    funext fun p ↦ (norm_sqrt_mul_cauchyZakReg hα p).symm]
  exact (continuous_const.mul (continuous_cauchyZakReg hα hw)).norm.continuousOn

private lemma cauchyZakModulus_pos {α w : ℝ} (hα : 0 < α) (hw : 0 < w)
    (p : ℝ × ℝ) (_ : p ∈ Set.Icc 0 α ×ˢ Set.Icc 0 α⁻¹) :
    0 < cauchyZakModulus α w p :=
  div_pos (mul_pos (div_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr hα))
    (Real.exp_pos _)) (norm_pos_iff.mpr (cauchyZakReg_denom_ne_zero hα hw p.1))

private lemma memLp_top_sqrt_mul_cauchyZakReg {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    MemLp (fun p : ℝ × ℝ ↦ (Real.sqrt α : ℂ) * cauchyZakReg α w p.1 p.2) ⊤ (rectMeasure α) :=
  memLp_of_continuous_rectMeasure hα (continuous_const.mul (continuous_cauchyZakReg hα hw)) ⊤

private def cauchyZakTopLp (α u : ℝ) (hα : 0 < α) (hu : 0 < u) : Lp ℂ ∞ (rectMeasure α) :=
  (memLp_top_sqrt_mul_cauchyZakReg hα hu).toLp
    (fun p ↦ (Real.sqrt α : ℂ) * cauchyZakReg α u p.1 p.2)

private lemma coeFn_cauchyZakTopLp_eq_zak {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    (cauchyZakTopLp α u hα hu : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α]
      zakTransformScaledLp α hα (cauchyKernelLp (u : ℂ) hu.ne') :=
  (memLp_top_sqrt_mul_cauchyZakReg hα hu).coeFn_toLp.trans
    (coeFn_zakTransformScaledLp_cauchyKernelLp hα hu).symm

private lemma norm_cauchyZakTopLp_ae {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    ∀ᵐ p ∂(rectMeasure α), ‖(cauchyZakTopLp α u hα hu : ℝ × ℝ → ℂ) p‖ = cauchyZakModulus α u p :=
  (memLp_top_sqrt_mul_cauchyZakReg hα hu).coeFn_toLp.mono fun p hp ↦ by
    dsimp only [cauchyZakTopLp]; rw [hp, norm_sqrt_mul_cauchyZakReg hα]

private lemma sInf_cauchyZakModulus_eq {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    sInf (cauchyZakModulus α w '' (Set.Icc 0 α ×ˢ Set.Icc 0 α⁻¹)) =
      (2 * Real.pi / Real.sqrt α) * (1 / (Real.exp (2 * Real.pi * w / α) + 1)) := by
  let K : Set (ℝ × ℝ) := Set.Icc 0 α ×ˢ Set.Icc 0 α⁻¹
  let R : ℝ := Real.exp (2 * Real.pi * w / α)
  have hR_pos : 0 < R := Real.exp_pos _
  have hp₀ : (α / 2, (0 : ℝ)) ∈ K :=
    ⟨⟨by positivity, by linarith⟩, ⟨le_rfl, (inv_pos.mpr hα).le⟩⟩
  have hval : cauchyZakModulus α w (α / 2, 0) = (2 * Real.pi / Real.sqrt α) * (1 / (R + 1)) := by
    dsimp only [cauchyZakModulus]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((α / 2 : ℝ) : ℂ) / (α : ℂ) =
        (Real.pi : ℂ) * Complex.I := by
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      push_cast; field_simp [hαc]
    rw [mul_zero, zero_mul, Real.exp_zero, mul_one, harg, Complex.exp_pi_mul_I, neg_one_mul,
      sub_neg_eq_add, show 2 * (Real.pi : ℂ) * (w : ℂ) / (α : ℂ) = ((2 * Real.pi * w / α : ℝ) : ℂ)
        by push_cast; rfl, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + R), add_comm 1 R,
      mul_one_div]
  have hlow : ∀ p ∈ K, (2 * Real.pi / Real.sqrt α) * (1 / (R + 1)) ≤ cauchyZakModulus α w p := by
    intro p hp; rw [cauchyZakModulus, mul_one_div]
    have hden_pos : 0 < ‖1 - Complex.exp (2 * Real.pi * Complex.I * p.1 / α) *
        Complex.exp (2 * Real.pi * w / α)‖ :=
      norm_pos_iff.mpr (cauchyZakReg_denom_ne_zero hα hw p.1)
    have hden_le : ‖1 - Complex.exp (2 * Real.pi * Complex.I * p.1 / α) *
        Complex.exp (2 * Real.pi * w / α)‖ ≤ R + 1 :=
      (norm_sub_le _ _).trans_eq (by
        rw [norm_one, norm_mul, norm_exp_two_pi_I_div, one_mul,
          show 2 * (Real.pi : ℂ) * (w : ℂ) / (α : ℂ) = ((2 * Real.pi * w / α : ℝ) : ℂ) by
            push_cast; rfl, Complex.norm_exp_ofReal, add_comm])
    have hnum_ge : 1 ≤ Real.exp (2 * Real.pi * p.2 * w) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hp.2.1) hw.le)
    calc (2 * Real.pi / Real.sqrt α) / (R + 1)
        ≤ (2 * Real.pi / Real.sqrt α) * Real.exp (2 * Real.pi * p.2 * w) / (R + 1) := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hnum_ge
      _ ≤ (2 * Real.pi / Real.sqrt α) * Real.exp (2 * Real.pi * p.2 * w) /
            ‖1 - Complex.exp (2 * Real.pi * Complex.I * p.1 / α) *
              Complex.exp (2 * Real.pi * w / α)‖ :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  refine le_antisymm ?_ (le_csInf ⟨_, (α / 2, 0), hp₀, rfl⟩ fun y ⟨p, hp, hpy⟩ ↦ hpy ▸ hlow p hp)
  exact csInf_le (((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (continuousOn_cauchyZakModulus hα hw)).bddBelow) ⟨(α / 2, 0), hp₀, hval⟩

private lemma sSup_cauchyZakModulus_eq {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    sSup (cauchyZakModulus α w '' (Set.Icc 0 α ×ˢ Set.Icc 0 α⁻¹)) =
      (2 * Real.pi / Real.sqrt α) *
        (Real.exp (2 * Real.pi * w / α) / (Real.exp (2 * Real.pi * w / α) - 1)) := by
  let K : Set (ℝ × ℝ) := Set.Icc 0 α ×ˢ Set.Icc 0 α⁻¹
  let R : ℝ := Real.exp (2 * Real.pi * w / α)
  have hR_gt : 1 < R := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * w / α)
  have hp₁ : ((0 : ℝ), α⁻¹) ∈ K := ⟨⟨le_rfl, hα.le⟩, ⟨(inv_pos.mpr hα).le, le_rfl⟩⟩
  have hval : cauchyZakModulus α w (0, α⁻¹) = (2 * Real.pi / Real.sqrt α) * (R / (R - 1)) := by
    dsimp only [cauchyZakModulus]
    rw [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, one_mul,
      show 2 * Real.pi * α⁻¹ * w = 2 * Real.pi * w / α by ring,
      show 2 * (Real.pi : ℂ) * (w : ℂ) / (α : ℂ) = ((2 * Real.pi * w / α : ℝ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr hR_gt), mul_div_assoc]
  have hhigh : ∀ p ∈ K, cauchyZakModulus α w p ≤ (2 * Real.pi / Real.sqrt α) * (R / (R - 1)) := by
    intro p hp; rw [cauchyZakModulus, ← mul_div_assoc]
    have hden_ge : R - 1 ≤ ‖1 - Complex.exp (2 * Real.pi * Complex.I * p.1 / α) *
        Complex.exp (2 * Real.pi * w / α)‖ := by
      have h1 : R = ‖Complex.exp (2 * Real.pi * Complex.I * p.1 / α) *
          Complex.exp (2 * Real.pi * w / α)‖ := by
        rw [norm_mul, norm_exp_two_pi_I_div, one_mul,
          show 2 * (Real.pi : ℂ) * (w : ℂ) / (α : ℂ) = ((2 * Real.pi * w / α : ℝ) : ℂ) by
            push_cast; rfl, Complex.norm_exp_ofReal]
      rw [norm_sub_rev, h1, ← norm_one (α := ℂ)]; exact norm_sub_norm_le _ _
    have hnum_le : Real.exp (2 * Real.pi * p.2 * w) ≤ R :=
      Real.exp_le_exp.mpr ((by gcongr; exact hp.2.2 : 2 * Real.pi * p.2 * w ≤
        2 * Real.pi * α⁻¹ * w).trans_eq (by ring))
    calc (2 * Real.pi / Real.sqrt α) * Real.exp (2 * Real.pi * p.2 * w) /
          ‖1 - Complex.exp (2 * Real.pi * Complex.I * p.1 / α) *
            Complex.exp (2 * Real.pi * w / α)‖
        ≤ (2 * Real.pi / Real.sqrt α) * R /
          ‖1 - Complex.exp (2 * Real.pi * Complex.I * p.1 / α) *
            Complex.exp (2 * Real.pi * w / α)‖ := by gcongr
      _ ≤ (2 * Real.pi / Real.sqrt α) * R / (R - 1) :=
          div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hR_gt) hden_ge
  refine le_antisymm (csSup_le ⟨_, (0, α⁻¹), hp₁, rfl⟩ fun y ⟨p, hp, hpy⟩ ↦ hpy ▸ hhigh p hp) ?_
  exact le_csSup (((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (continuousOn_cauchyZakModulus hα hw)).bddAbove) ⟨(0, α⁻¹), hp₁, hval⟩

/-- On the critical hyperbola `α * β = 1` (`0 < α`), the Cauchy kernel `cauchyKernel w` generates
a Gabor frame in `L²(ℝ, ℂ)` for every `w ∈ ℂ` with `w.re ≠ 0`. -/
theorem isGaborFrame_cauchyKernel_critical {α : ℝ} {w : ℂ} (hα : 0 < α) (hw : w.re ≠ 0) :
    IsGaborFrame (cauchyKernel w) α α⁻¹ := by
  rw [isGaborFrame_cauchyKernel_iff_abs_re hw, isGaborFrame_iff]
  have hu : 0 < |w.re| := abs_pos.mpr hw
  have hu' : (↑|w.re| : ℂ).re ≠ 0 := by simpa using hu.ne'
  exact ⟨memLp_two_cauchyKernel hu', isGaborFrameLp_critical_of_continuousOn hα
    (coeFn_cauchyZakTopLp_eq_zak hα hu) (continuousOn_cauchyZakModulus hα hu)
    (norm_cauchyZakTopLp_ae hα hu) (cauchyZakModulus_pos hα hu)⟩

/-- Exact optimal lower Gabor frame bound of `cauchyKernel w` (`w.re ≠ 0`) on the critical
hyperbola `(α, α⁻¹)` (`0 < α`). -/
theorem lowerFrameBound_cauchyKernel_critical {α : ℝ} {w : ℂ} (hα : 0 < α) (hw : w.re ≠ 0) :
    lowerFrameBound (cauchyKernel w) α α⁻¹ =
      4 * Real.pi ^ 2 / α * (1 / (Real.exp (2 * Real.pi * |w.re| / α) + 1)) ^ 2 := by
  rw [lowerFrameBound_cauchyKernel_eq_abs_re hw]
  have hu : 0 < |w.re| := abs_pos.mpr hw
  have hu' : (↑|w.re| : ℂ).re ≠ 0 := by simpa using hu.ne'
  rw [lowerFrameBound_eq_lowerFrameBoundLp (memLp_two_cauchyKernel hu'),
    ← cauchyKernelLp_def _ hu',
    lowerFrameBoundLp_critical_eq_of_continuousOn hα (coeFn_cauchyZakTopLp_eq_zak hα hu)
      (continuousOn_cauchyZakModulus hα hu) (norm_cauchyZakTopLp_ae hα hu)
      (cauchyZakModulus_pos hα hu),
    sInf_cauchyZakModulus_eq hα hu, mul_pow, div_pow, Real.sq_sqrt hα.le]; ring

/-- Exact optimal upper Gabor frame bound of `cauchyKernel w` (`w.re ≠ 0`) on the critical
hyperbola `(α, α⁻¹)` (`0 < α`). -/
theorem upperFrameBound_cauchyKernel_critical {α : ℝ} {w : ℂ} (hα : 0 < α) (hw : w.re ≠ 0) :
    upperFrameBound (cauchyKernel w) α α⁻¹ =
      4 * Real.pi ^ 2 / α *
        (Real.exp (2 * Real.pi * |w.re| / α) / (Real.exp (2 * Real.pi * |w.re| / α) - 1)) ^ 2 := by
  rw [upperFrameBound_cauchyKernel_eq_abs_re hw]
  have hu : 0 < |w.re| := abs_pos.mpr hw
  have hu' : (↑|w.re| : ℂ).re ≠ 0 := by simpa using hu.ne'
  rw [upperFrameBound_eq_upperFrameBoundLp (memLp_two_cauchyKernel hu'),
    ← cauchyKernelLp_def _ hu',
    upperFrameBoundLp_critical_eq_of_continuousOn hα (coeFn_cauchyZakTopLp_eq_zak hα hu)
      (continuousOn_cauchyZakModulus hα hu) (norm_cauchyZakTopLp_ae hα hu)
      (cauchyZakModulus_pos hα hu),
    sSup_cauchyZakModulus_eq hα hu, mul_pow, div_pow, Real.sq_sqrt hα.le]; ring

/-- Concrete non-vacuity witness: the Cauchy kernel `t ↦ (t - i)⁻¹` (`w = 1`) generates a Gabor
frame at critical lattice parameters `(1, 1)`. -/
theorem isGaborFrame_cauchyKernel_one_one_one :
    IsGaborFrame (cauchyKernel 1) 1 1 := by
  simpa using isGaborFrame_cauchyKernel_critical (w := 1) zero_lt_one (by simp)

end Papers.arxiv_2212_08915

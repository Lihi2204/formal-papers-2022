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

public import Papers.arxiv_2212_08915.FrameOperatorFormula

/-!
# Canonical Dual Window for the Cauchy Kernel Gabor Frame

Formalization of the canonical dual window $\gamma = S^{-1} g$ for the Cauchy kernel Gabor
frame $\mathfrak{G}(g_w; \alpha, \beta)$ ($\alpha, \beta > 0$, $\alpha\beta \le 1$,
$w \in \mathbb{C} \setminus i\mathbb{R}$) from Yurii Belov, Aleksei Kulikov, and Yurii
Lyubarskii, *Gabor frame operator for the Cauchy kernel* (`arXiv:2212.08915v1`,
`main.tex`), under standard Lean axioms. Frequency support and
rational trigonometric-polynomial structure are formalized in `DualWindowSupport` and
`DualWindowTrigPoly`.

## Main declarations

- Spectral representation & dual reconstruction (`Papers.arxiv_2212_08915`): `cauchyDualSymbol`,
  `cauchyDualSymbolLp`, `coeFn_cauchyDualSymbolLp`, `integrable_cauchyDualSymbol`,
  `memLp_two_cauchyDualSymbol`, `canonicalDualWindowLp_cauchyKernelLp_eq_spectral`,
  `coeFn_canonicalDualWindowLp_cauchyKernelLp_ae`,
  `hasSum_cauchyKernel_canonicalDual_reconstruct`,
  `hasSum_canonicalDual_cauchyKernel_reconstruct`,
  `norm_analysisCLM_canonicalDual_cauchyKernel_le`.
- Explicit $\alpha\beta \ge 1/2$ formula (Theorem 1.2 `\label{main2}`)
  (`Papers.arxiv_2212_08915`): `cauchyDualHalf`, `cauchyDualHalfExp`,
  `cauchyDualHalfExp_eq_cauchyDualHalf`, `cauchyDualSymbol_ae_eq_of_half_le_mul`,
  `coeFn_canonicalDualWindowLp_exp_of_half_le_mul`,
  `coeFn_canonicalDualWindowLp_of_half_le_mul`.

## Source correspondence

From `main.tex` (`arXiv:2212.08915v1`):
- Section 1, dual frame reconstruction and minimal $\ell^2$ norm (lines 227–240):
  `hasSum_cauchyKernel_canonicalDual_reconstruct`,
  `hasSum_canonicalDual_cauchyKernel_reconstruct`,
  `norm_analysisCLM_canonicalDual_cauchyKernel_le`.
- Section 1, Theorem 1.2 (`\label{main2}`, explicit $\gamma$ for $\alpha\beta \ge 1/2$) and
  Section 3b (lines 548–571): `cauchyDualSymbol`, `cauchyDualSymbolLp`,
  `coeFn_cauchyDualSymbolLp`, `integrable_cauchyDualSymbol`, `memLp_two_cauchyDualSymbol`,
  `canonicalDualWindowLp_cauchyKernelLp_eq_spectral`,
  `coeFn_canonicalDualWindowLp_cauchyKernelLp_ae`, `cauchyDualHalf`, `cauchyDualHalfExp`,
  `cauchyDualHalfExp_eq_cauchyDualHalf`, `cauchyDualSymbol_ae_eq_of_half_le_mul`,
  `coeFn_canonicalDualWindowLp_exp_of_half_le_mul`,
  `coeFn_canonicalDualWindowLp_of_half_le_mul`.
- Frequency support, one-sided exponential dual support, and rational trigonometric-polynomial
  structure (line 312): see `DualWindowSupport` and `DualWindowTrigPoly`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_08915

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

/-! ### 1. Spectral representation of `canonicalDualWindowLp` and dual reconstruction -/

/-- Compactly supported dual Fourier symbol
`ξ ↦ 1_{[-(2α)⁻¹, (2α)⁻¹]}(ξ) * (π * exp (2π w ξ) / cauchyCombSymbol α β w ξ)`. -/
def cauchyDualSymbol (α β w : ℝ) (ξ : ℝ) : ℂ :=
  Set.indicator (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹)
    (fun x ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * x) /
      cauchyCombSymbol α β w x) ξ

theorem cauchyDualSymbol_def (α β w : ℝ) :
    cauchyDualSymbol α β w = Set.indicator (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹)
      (fun x ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * x) /
        cauchyCombSymbol α β w x) := by rfl

@[simp, grind =] theorem cauchyDualSymbol_apply (α β w : ℝ) (ξ : ℝ) :
    cauchyDualSymbol α β w ξ = Set.indicator (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹)
      (fun x ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * x) /
        cauchyCombSymbol α β w x) ξ := by rfl

private lemma cauchyDualSymbol_setup {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    let g₀ : ℝ → ℂ := fun x ↦
      (Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * x) / cauchyCombSymbol α β w x
    let M : ℝ := Real.pi * Real.exp (Real.pi * |w| / α) /
      (Real.pi * Real.exp (-2 * Real.pi * |w| / α))
    AEStronglyMeasurable g₀ volume ∧ ∀ x ∈ Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹, ‖g₀ x‖ ≤ M := by
  intro g₀ M
  have hcomb_eq : cauchyCombSymbol α β w = Complex.ofReal ∘ cauchyCombSpectrum α β w :=
    funext fun _ ↦ cauchyCombSymbol_apply _ _ _ _
  have hmeas_comb : Measurable (cauchyCombSymbol α β w) :=
    hcomb_eq ▸ Complex.continuous_ofReal.measurable.comp (measurable_cauchyCombSpectrum hβ)
  have hmeas_num :
      Measurable (fun x : ℝ ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * x)) := by
    fun_prop
  refine ⟨(hmeas_num.div hmeas_comb).aestronglyMeasurable, fun x hx ↦ ?_⟩
  have hm₀ : 0 < Real.pi * Real.exp (-2 * Real.pi * |w| / α) :=
    mul_pos Real.pi_pos (Real.exp_pos _)
  have hden : Real.pi * Real.exp (-2 * Real.pi * |w| / α) ≤ ‖cauchyCombSymbol α β w x‖ := by
    rw [norm_cauchyCombSymbol]; exact cauchyCombSpectrum_ge_of_mul_le_one hα hβ hαβ x
  have hnum : ‖(Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * x)‖ ≤
      Real.pi * Real.exp (Real.pi * |w| / α) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      show 2 * (Real.pi : ℂ) * (w : ℂ) * (x : ℂ) =
          ((2 * Real.pi * w * x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp_ofReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) Real.pi_pos.le
    calc 2 * Real.pi * w * x ≤ |2 * Real.pi * w * x| := le_abs_self _
      _ = 2 * Real.pi * |w| * |x| := by
          rw [abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      _ ≤ 2 * Real.pi * |w| * (2 * α)⁻¹ := by gcongr; exact abs_le.mpr hx
      _ = Real.pi * |w| / α := by field_simp [hα.ne']
  dsimp only [g₀, M]; rw [norm_div]; exact div_le_div₀ (by positivity) hnum hm₀ hden

/-- `cauchyDualSymbol α β w` is Lebesgue integrable for `0 < α`, `0 < β`, `α * β ≤ 1`. -/
theorem integrable_cauchyDualSymbol {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    Integrable (cauchyDualSymbol α β w) (volume : Measure ℝ) := by
  have : Fact (volume (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  obtain ⟨hmeas, hM⟩ := cauchyDualSymbol_setup (w := w) hα hβ hαβ
  rw [cauchyDualSymbol_def, integrable_indicator_iff measurableSet_Icc]
  exact (integrable_const _).mono' hmeas.restrict
    ((ae_restrict_mem measurableSet_Icc).mono hM)

/-- `cauchyDualSymbol α β w` belongs to `L²(ℝ, ℂ)` for `0 < α`, `0 < β`, `α * β ≤ 1`. -/
theorem memLp_two_cauchyDualSymbol {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    MemLp (cauchyDualSymbol α β w) 2 (volume : Measure ℝ) := by
  have : Fact (volume (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  obtain ⟨hmeas, hM⟩ := cauchyDualSymbol_setup (w := w) hα hβ hαβ
  let S : Set ℝ := Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹
  let g₀ : ℝ → ℂ := fun x ↦
    (Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * x) / cauchyCombSymbol α β w x
  rw [memLp_two_iff_integrable_sq_norm
    (integrable_cauchyDualSymbol hα hβ hαβ).aestronglyMeasurable]
  have hsq : (fun ξ : ℝ ↦ ‖cauchyDualSymbol α β w ξ‖ ^ 2) =
      Set.indicator S (fun ξ ↦ ‖g₀ ξ‖ ^ 2) := funext fun ξ ↦ by
    rw [cauchyDualSymbol_apply]; by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, norm_zero,
        zero_pow two_ne_zero]
  rw [hsq, integrable_indicator_iff measurableSet_Icc]
  exact (integrable_const _).mono' (hmeas.norm.pow 2).restrict
    ((ae_restrict_mem measurableSet_Icc).mono fun ξ hξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM ξ hξ) 2)

/-- Bundled `L²(ℝ, ℂ)` dual Fourier symbol `cauchyDualSymbolLp`. -/
def cauchyDualSymbolLp (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_cauchyDualSymbol hα hβ hαβ).toLp (cauchyDualSymbol α β w)

theorem cauchyDualSymbolLp_def (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    cauchyDualSymbolLp α β w hα hβ hαβ =
      (memLp_two_cauchyDualSymbol hα hβ hαβ).toLp (cauchyDualSymbol α β w) := by rfl

/-- Almost-everywhere evaluation of `cauchyDualSymbolLp`. -/
theorem coeFn_cauchyDualSymbolLp (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    (⇑(cauchyDualSymbolLp α β w hα hβ hαβ) : ℝ → ℂ) =ᵐ[volume] cauchyDualSymbol α β w :=
  (memLp_two_cauchyDualSymbol hα hβ hαβ).coeFn_toLp

private lemma coeFn_fourierInv_toLp_of_integrable {g : ℝ → ℂ} (hg₁ : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    (⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg₂.toLp g)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
    hg₁.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
  change ((𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) φ = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hg₁ hg₂.coeFn_toLp φ

/-- **Spectral representation of the canonical dual window**: for $\alpha, \beta, w > 0$ with
$\alpha\beta \le 1$, $\gamma = \frac{\alpha}{\pi}\sin(\frac{\pi}{\alpha}(\cdot + i w)) \cdot
\mathcal{F}^{-1}(\text{cauchyDualSymbolLp})$. -/
theorem canonicalDualWindowLp_cauchyKernelLp_eq_spectral {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
          (by simpa using hw.ne')) =
      ((α / Real.pi : ℝ) : ℂ) • sinShiftPosCLM α w
        ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (cauchyDualSymbolLp α β w hα hβ hαβ)) := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  let hf := isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ hw'
  change canonicalDualWindowLp hf = _
  rw [canonicalDualWindowLp_def, gaborFrameEquiv_symm_cauchyKernelLp_apply hα hβ hαβ hw,
    cauchyInvFrameOperatorFormulaCLM_apply, sinShiftNegCLM_cauchyKernelLp hw,
    Lp.fourierMultiplierCLM_apply]
  have hsym : (cauchyCombInvSymbolLp α β w hα hβ hαβ •
      Lp.fourierTransformₗᵢ ℝ ℂ (sinDivKernelLp α w hw.ne') : Lp ℂ 2 volume) =
      cauchyDualSymbolLp α β w hα hβ hαβ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (cauchyCombInvSymbolLp α β w hα hβ hαβ)
        (Lp.fourierTransformₗᵢ ℝ ℂ (sinDivKernelLp α w hw.ne')),
      coeFn_cauchyCombInvSymbolLp α β w hα hβ hαβ, coeFn_fourier_sinDivKernelLp hα hw.ne',
      coeFn_cauchyDualSymbolLp α β w hα hβ hαβ] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3, h4, cauchyDualSymbol_apply]
    by_cases hξ : ξ ∈ Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, inv_mul_eq_div]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, mul_zero]
  have hF : (𝓕 (sinDivKernelLp α w hw.ne') : Lp ℂ 2 volume) =
      Lp.fourierTransformₗᵢ ℝ ℂ (sinDivKernelLp α w hw.ne') := rfl
  rw [hF, hsym]; rfl

/-- Almost-everywhere spectral evaluation of `canonicalDualWindowLp` for `0 < α`, `0 < β`,
`α * β ≤ 1`, `0 < w`. -/
theorem coeFn_canonicalDualWindowLp_cauchyKernelLp_ae {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    (⇑(canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
          (by simpa using hw.ne'))) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ((α / Real.pi : ℝ) : ℂ) * sinShiftPos α w t *
        𝓕⁻ (cauchyDualSymbol α β w) t := by
  rw [canonicalDualWindowLp_cauchyKernelLp_eq_spectral hα hβ hαβ hw]
  let u := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (cauchyDualSymbolLp α β w hα hβ hαβ)
  have hu : (⇑u : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ (cauchyDualSymbol α β w) :=
    coeFn_fourierInv_toLp_of_integrable (integrable_cauchyDualSymbol hα hβ hαβ)
      (memLp_two_cauchyDualSymbol hα hβ hαβ)
  filter_upwards [Lp.coeFn_smul ((α / Real.pi : ℝ) : ℂ) (sinShiftPosCLM α w u),
    coeFn_sinShiftPosCLM α w u, hu] with t h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring

/-- Primal-to-dual Gabor frame reconstruction `f = ∑_{m,n} ⟨f, g_{m,n}⟩ γ_{m,n}` for the Cauchy
kernel (`main.tex:229, 233`). -/
theorem hasSum_cauchyKernel_canonicalDual_reconstruct {α β : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : w.re ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun km : ℤ × ℤ ↦
        ⟪gaborSystemLp (cauchyKernelLp w hw) α β km, f⟫_ℂ •
          gaborSystemLp
            (canonicalDualWindowLp
              (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw)) α β km) f :=
  hasSum_canonicalDualWindowLp_reconstruct (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw) f

/-- Dual-to-primal Gabor frame reconstruction `f = ∑_{m,n} ⟨f, γ_{m,n}⟩ g_{m,n}` for the Cauchy
kernel (`main.tex:229, 233`). -/
theorem hasSum_canonicalDual_cauchyKernel_reconstruct {α β : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : w.re ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun km : ℤ × ℤ ↦
        ⟪gaborSystemLp
            (canonicalDualWindowLp
              (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw)) α β km, f⟫_ℂ •
          gaborSystemLp (cauchyKernelLp w hw) α β km) f := by
  let hf := isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw
  have hdual_eq : ∀ km : ℤ × ℤ, hf.isHilbertFrame_optimal.dualFamily km =
      gaborSystemLp (canonicalDualWindowLp hf) α β km := fun km ↦ by
    rw [InnerProductSpace.IsHilbertFrame.dualFamily_apply, ← gaborFrameEquiv_def hf,
      gaborFrameEquiv_symm_gaborSystemLp hf km]
  have hs := hf.isHilbertFrame_optimal.isBesselFamily.hasSum_synthesisCLM
    ((hf.isHilbertFrame_optimal.isHilbertFrame_dualFamily).isBesselFamily.analysisCLM f)
  rw [hf.isHilbertFrame_optimal.synthesisCLM_dualFamily_analysisCLM] at hs
  exact hs.congr_fun fun km ↦ by
    rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply, hdual_eq km]

/-- Minimal `ℓ²`-norm property of the canonical dual Gabor coefficients for the Cauchy kernel
(`main.tex:231–235`). -/
theorem norm_analysisCLM_canonicalDual_cauchyKernel_le {α β : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : w.re ≠ 0)
    {f : Lp ℂ 2 (volume : Measure ℝ)} {c : lp (fun _ : ℤ × ℤ ↦ ℂ) 2}
    (hc : (isGaborFrameLp_cauchyKernelLp hα hβ hαβ
        hw).isHilbertFrame_optimal.isBesselFamily.synthesisCLM c = f) :
    ‖(isGaborFrameLp_canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp hα hβ hαβ
          hw)).isHilbertFrame_optimal.isBesselFamily.analysisCLM f‖ ≤ ‖c‖ :=
  norm_analysisCLM_canonicalDualWindowLp_le
    (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw) hc

/-! ### 2. Explicit dual window for `1 / 2 ≤ α * β` (Theorem 1.2 `\label{main2}`) -/

/-- Theorem 1.2 explicit canonical dual window in $\cos/\cosh$ form for
$\alpha\beta \ge 1/2$, with $\varepsilon = \alpha^{-1} - \beta$. -/
def cauchyDualHalf (α β w t : ℝ) : ℂ :=
  let ε : ℝ := α⁻¹ - β
  let zP : ℂ := (t : ℂ) + Complex.I * w
  let zN : ℂ := (t : ℂ) - Complex.I * w
  ((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * zP) *
    (Complex.sin (((Real.pi * (β - ε) : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP) +
      (Complex.cos (((Real.pi * β : ℝ) : ℂ) * zN) /
        ((Real.cosh (2 * Real.pi * w * β) : ℝ) : ℂ)) *
        (Complex.sin (((Real.pi * ε : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP)))

theorem cauchyDualHalf_def (α β w : ℝ) :
    cauchyDualHalf α β w = fun t : ℝ ↦
      let ε : ℝ := α⁻¹ - β
      let zP : ℂ := (t : ℂ) + Complex.I * w
      let zN : ℂ := (t : ℂ) - Complex.I * w
      ((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * zP) *
        (Complex.sin (((Real.pi * (β - ε) : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP) +
          (Complex.cos (((Real.pi * β : ℝ) : ℂ) * zN) /
            ((Real.cosh (2 * Real.pi * w * β) : ℝ) : ℂ)) *
            (Complex.sin (((Real.pi * ε : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP))) := by rfl

@[simp, grind =] theorem cauchyDualHalf_apply (α β w t : ℝ) :
    cauchyDualHalf α β w t =
      let ε : ℝ := α⁻¹ - β
      let zP : ℂ := (t : ℂ) + Complex.I * w
      let zN : ℂ := (t : ℂ) - Complex.I * w
      ((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * zP) *
        (Complex.sin (((Real.pi * (β - ε) : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP) +
          (Complex.cos (((Real.pi * β : ℝ) : ℂ) * zN) /
            ((Real.cosh (2 * Real.pi * w * β) : ℝ) : ℂ)) *
            (Complex.sin (((Real.pi * ε : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP))) := by rfl

/-- Section 3b exponential form of the canonical dual window for $\alpha\beta \ge 1/2$. -/
def cauchyDualHalfExp (α β w t : ℝ) : ℂ :=
  let ε : ℝ := α⁻¹ - β
  let zP : ℂ := (t : ℂ) + Complex.I * w
  ((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * zP) *
    (Complex.sin (((Real.pi * (β - ε) : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP) +
      (Complex.exp ((Real.pi * w * β : ℝ) - Real.pi * Complex.I * β * t) /
          (1 + Complex.exp (4 * Real.pi * w * β)) +
        Complex.exp (-(Real.pi * w * β : ℝ) + Real.pi * Complex.I * β * t) /
          (1 + Complex.exp (-4 * Real.pi * w * β))) *
        (Complex.sin (((Real.pi * ε : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP)))

theorem cauchyDualHalfExp_def (α β w : ℝ) :
    cauchyDualHalfExp α β w = fun t : ℝ ↦
      let ε : ℝ := α⁻¹ - β
      let zP : ℂ := (t : ℂ) + Complex.I * w
      ((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * zP) *
        (Complex.sin (((Real.pi * (β - ε) : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP) +
          (Complex.exp ((Real.pi * w * β : ℝ) - Real.pi * Complex.I * β * t) /
              (1 + Complex.exp (4 * Real.pi * w * β)) +
            Complex.exp (-(Real.pi * w * β : ℝ) + Real.pi * Complex.I * β * t) /
              (1 + Complex.exp (-4 * Real.pi * w * β))) *
            (Complex.sin (((Real.pi * ε : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP))) := by rfl

@[simp, grind =] theorem cauchyDualHalfExp_apply (α β w t : ℝ) :
    cauchyDualHalfExp α β w t =
      let ε : ℝ := α⁻¹ - β
      let zP : ℂ := (t : ℂ) + Complex.I * w
      ((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * zP) *
        (Complex.sin (((Real.pi * (β - ε) : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP) +
          (Complex.exp ((Real.pi * w * β : ℝ) - Real.pi * Complex.I * β * t) /
              (1 + Complex.exp (4 * Real.pi * w * β)) +
            Complex.exp (-(Real.pi * w * β : ℝ) + Real.pi * Complex.I * β * t) /
              (1 + Complex.exp (-4 * Real.pi * w * β))) *
            (Complex.sin (((Real.pi * ε : ℝ) : ℂ) * zP) / ((Real.pi : ℂ) * zP))) := by rfl

/-- Exact algebraic equivalence between the Section 3b exponential formula `cauchyDualHalfExp` and
Theorem 1.2's `cauchyDualHalf`. -/
theorem cauchyDualHalfExp_eq_cauchyDualHalf (α β w t : ℝ) :
    cauchyDualHalfExp α β w t = cauchyDualHalf α β w t := by
  rw [cauchyDualHalfExp_apply, cauchyDualHalf_apply]; dsimp only; congr 2; congr 1
  let x : ℂ := ((2 * Real.pi * w * β : ℝ) : ℂ)
  let y : ℂ := ((Real.pi * β * t : ℝ) : ℂ)
  have hcosh : ((Real.cosh (2 * Real.pi * w * β) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hcos_eq : Complex.cos (((Real.pi * β : ℝ) : ℂ) * ((t : ℂ) - Complex.I * w)) =
      (Complex.exp (x / 2 + Complex.I * y) + Complex.exp (-(x / 2 + Complex.I * y))) / 2 := by
    rw [Complex.cos]; congr 2
    · congr 1; dsimp only [x, y]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
    · congr 1; dsimp only [x, y]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hcosh_eq : ((Real.cosh (2 * Real.pi * w * β) : ℝ) : ℂ) =
      (Complex.exp x + Complex.exp (-x)) / 2 := by
    rw [Real.cosh_eq]; push_cast; dsimp only [x]; push_cast; ring
  have hE2x : Complex.exp (4 * (Real.pi : ℂ) * w * β) = Complex.exp x * Complex.exp x := by
    rw [← Complex.exp_add]; congr 1; dsimp only [x]; push_cast; ring
  have hEm2x : Complex.exp (-4 * (Real.pi : ℂ) * w * β) =
      Complex.exp (-x) * Complex.exp (-x) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [x]; push_cast; ring
  have hsum_ne : Complex.exp x + Complex.exp (-x) ≠ 0 := fun hz ↦
    hcosh (by rw [hcosh_eq, hz, zero_div])
  have hmul_x : Complex.exp x * Complex.exp (-x) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hcos_eq, hcosh_eq, hE2x, hEm2x,
    show Complex.exp ((Real.pi * w * β : ℝ) - Real.pi * Complex.I * β * t) =
        Complex.exp x * Complex.exp (-(x / 2 + Complex.I * y)) by
      rw [← Complex.exp_add]; congr 1; dsimp only [x, y]; push_cast; ring,
    show Complex.exp (-(Real.pi * w * β : ℝ) + Real.pi * Complex.I * β * t) =
        Complex.exp (-x) * Complex.exp (x / 2 + Complex.I * y) by
      rw [← Complex.exp_add]; congr 1; dsimp only [x, y]; push_cast; ring,
    show 1 + Complex.exp (-x) * Complex.exp (-x) =
        Complex.exp (-x) * (Complex.exp x + Complex.exp (-x)) by
      rw [mul_add, mul_comm (Complex.exp (-x)) (Complex.exp x), hmul_x],
    show 1 + Complex.exp x * Complex.exp x =
        Complex.exp x * (Complex.exp x + Complex.exp (-x)) by
      rw [mul_add, hmul_x, add_comm]]
  field_simp [Complex.exp_ne_zero x, Complex.exp_ne_zero (-x), hsum_ne]; ring

private lemma fourierInv_indicator_Ioo_exp {a b w : ℝ} (hab : a ≤ b) (hw : 0 < w) (t : ℝ) :
    𝓕⁻ (Set.indicator (Set.Ioo a b)
        (fun ξ : ℝ ↦ Complex.exp (-2 * Real.pi * w * ξ))) t =
      (Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w) * b) -
        Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w) * a)) /
        (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w)) := by
  let z : ℂ := (t : ℂ) + Complex.I * w
  have hz : z ≠ 0 := fun h0 ↦ by have him := congrArg Complex.im h0; simp [z, hw.ne'] at him
  have hk : (2 * (Real.pi : ℂ) * Complex.I * z) ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) hz
  rw [Real.fourierInv_eq']
  have hcongr : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
        Set.indicator (Set.Ioo a b) (fun u ↦ Complex.exp (-2 * Real.pi * w * u)) ξ) =
      Set.indicator (Set.Ioo a b)
        (fun ξ : ℝ ↦ Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * z) * ξ)) := by
    ext ξ; by_cases hξ : ξ ∈ Set.Ioo a b
    · simp only [Set.indicator_of_mem hξ, RCLike.inner_apply, conj_trivial, smul_eq_mul,
        ← Complex.exp_add]
      congr 1; dsimp only [z]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
    · simp only [Set.indicator_of_notMem hξ, smul_zero]
  rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_exp_mul_complex hk]

private lemma integrable_exp_mul_indicator_Ioo (a b w t : ℝ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
      Set.indicator (Set.Ioo a b) (fun u ↦ Complex.exp (-2 * Real.pi * w * u)) ξ) volume := by
  have : Fact (volume (Set.Ioo a b) < ⊤) := ⟨measure_Ioo_lt_top⟩
  let M : ℝ := max (Real.exp (-2 * Real.pi * w * a)) (Real.exp (-2 * Real.pi * w * b))
  have hf_meas : AEStronglyMeasurable (fun ξ : ℝ ↦
      Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) *
        Complex.exp (-2 * Real.pi * w * ξ)) volume := by fun_prop
  have hcongr : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
        Set.indicator (Set.Ioo a b) (fun u ↦ Complex.exp (-2 * Real.pi * w * u)) ξ) =
      Set.indicator (Set.Ioo a b) (fun ξ : ℝ ↦
        Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) *
          Complex.exp (-2 * Real.pi * w * ξ)) := by
    ext ξ; by_cases hξ : ξ ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, smul_eq_mul]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, smul_zero]
  rw [hcongr, integrable_indicator_iff measurableSet_Ioo]
  refine (integrable_const M).mono' hf_meas.restrict ((ae_restrict_mem measurableSet_Ioo).mono ?_)
  intro ξ hξ
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    show -2 * (Real.pi : ℂ) * (w : ℂ) * (ξ : ℂ) = ((-2 * Real.pi * w * ξ : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_exp_ofReal]
  rcases le_total 0 w with hw | hw
  · have hnn : 0 ≤ 2 * Real.pi * w := by positivity
    exact le_max_of_le_left (Real.exp_le_exp.mpr (by nlinarith [hξ.1.le, hnn]))
  · have hnp : 2 * Real.pi * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hw
    exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith [hξ.2.le, hnp]))

/-- Section 3b piecewise Fourier representation of `cauchyDualSymbol` for `1 / 2 ≤ α * β` and
`α * β ≤ 1` (`main.tex:566`). -/
theorem cauchyDualSymbol_ae_eq_of_half_le_mul {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hhalf : 1 / 2 ≤ α * β) (hαβ : α * β ≤ 1) :
    cauchyDualSymbol α β w =ᵐ[volume] fun ξ : ℝ ↦
      Set.indicator (Set.Ioo (-(β - (2 * α)⁻¹)) (β - (2 * α)⁻¹))
        (fun x ↦ Complex.exp (-2 * Real.pi * w * x)) ξ +
      (1 + Complex.exp (-4 * Real.pi * w * β))⁻¹ *
        Set.indicator (Set.Ioo (β - (2 * α)⁻¹) (2 * α)⁻¹)
          (fun x ↦ Complex.exp (-2 * Real.pi * w * x)) ξ +
      (1 + Complex.exp (4 * Real.pi * w * β))⁻¹ *
        Set.indicator (Set.Ioo (-(2 * α)⁻¹) (-(β - (2 * α)⁻¹)))
          (fun x ↦ Complex.exp (-2 * Real.pi * w * x)) ξ := by
  let L : ℝ := β - (2 * α)⁻¹
  have h2α_le : (2 * α)⁻¹ ≤ β := by rw [← one_div, div_le_iff₀ (mul_pos two_pos hα)]; linarith
  have hβ_le : β ≤ α⁻¹ := by rw [← one_div, le_div_iff₀ hα]; linarith
  have hL0 : 0 ≤ L := sub_nonneg.mpr h2α_le
  have hL1 : L ≤ (2 * α)⁻¹ := by
    have : α⁻¹ = (2 * α)⁻¹ + (2 * α)⁻¹ := by field_simp [hα.ne']; ring
    dsimp only [L]; linarith
  let E : Set ℝ := {-(2 * α)⁻¹, -L, L, (2 * α)⁻¹}
  have hE_null : volume E = 0 := (Set.Finite.countable (by simp [E])).measure_zero volume
  have hae : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ E :=
    ae_iff.mpr (by simp only [not_not, Set.ofPred_mem_eq]; exact hE_null)
  filter_upwards [hae] with ξ hξ_notE
  have hne1 : ξ ≠ -(2 * α)⁻¹ := fun h ↦ hξ_notE (by simp [E, h])
  have hne2 : ξ ≠ -L := fun h ↦ hξ_notE (by simp [E, h])
  have hne3 : ξ ≠ L := fun h ↦ hξ_notE (by simp [E, h])
  have hne4 : ξ ≠ (2 * α)⁻¹ := fun h ↦ hξ_notE (by simp [E, h])
  by_cases hIoo : ξ ∈ Set.Ioo (-(2 * α)⁻¹) (2 * α)⁻¹
  · have hIcc : ξ ∈ Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹ := Set.Ioo_subset_Icc_self hIoo
    have hcomb : cauchyCombSpectrum α β w ξ = Real.pi * Real.exp (4 * Real.pi * w * ξ) *
        ((if ξ < -L then Real.exp (4 * Real.pi * w * β) else 0) + 1 +
          (if L < ξ then Real.exp (-4 * Real.pi * w * β) else 0)) := by
      have htwo : (2 * α)⁻¹ + (2 * α)⁻¹ = α⁻¹ := by field_simp [hα.ne']; ring
      have h2β : α⁻¹ ≤ 2 * β := by rw [← one_div, div_le_iff₀ hα]; linarith
      have ha : ((-2 : ℤ) : ℝ) ≤ (ξ - (2 * α)⁻¹) / β := by
        rw [le_div_iff₀ hβ]; push_cast; linarith [hIoo.1, htwo, h2β]
      have hb : (ξ + (2 * α)⁻¹) / β ≤ (2 : ℤ) := by
        rw [div_le_iff₀ hβ]; push_cast; linarith [hIoo.2, htwo, h2β]
      rw [cauchyCombSpectrum_eq_sum_Icc hβ ha hb,
        show (Finset.Icc (-2 : ℤ) 2) = ({-2, -1, 0, 1, 2} : Finset ℤ) by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hm2 : Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * (-2 : ℤ))
          ((2 * α)⁻¹ + β * (-2 : ℤ)))
          (fun x ↦ Real.exp (4 * Real.pi * w * (x - β * (-2 : ℤ)))) ξ = 0 :=
        Set.indicator_of_notMem (fun h : ξ ∈ Set.Icc _ _ ↦ by
          push_cast at h; linarith [h.2, hIoo.1, h2β, htwo]) _
      have hm1 : Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * (-1 : ℤ))
          ((2 * α)⁻¹ + β * (-1 : ℤ)))
          (fun x ↦ Real.exp (4 * Real.pi * w * (x - β * (-1 : ℤ)))) ξ =
          if ξ < -L then Real.exp (4 * Real.pi * w * ξ) * Real.exp (4 * Real.pi * w * β)
          else 0 := by
        have hiff : ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * (-1 : ℤ))
            ((2 * α)⁻¹ + β * (-1 : ℤ)) ↔ ξ < -L := by
          simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, Set.mem_Icc, L]
          exact ⟨fun ⟨_, h⟩ ↦ lt_of_le_of_ne (by linarith) hne2,
            fun h ↦ ⟨by linarith [hIoo.1, hβ], by linarith⟩⟩
        split_ifs with hlt
        · rw [Set.indicator_of_mem (hiff.mpr hlt), Int.cast_neg, Int.cast_one, mul_neg, mul_one,
            sub_neg_eq_add, ← Real.exp_add]; congr 1; ring
        · exact Set.indicator_of_notMem (mt hiff.mp hlt) _
      have h0 : Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * (0 : ℤ))
          ((2 * α)⁻¹ + β * (0 : ℤ)))
          (fun x ↦ Real.exp (4 * Real.pi * w * (x - β * (0 : ℤ)))) ξ =
          Real.exp (4 * Real.pi * w * ξ) := by
        rw [Set.indicator_of_mem (by simpa using hIcc)]; simp
      have hp1 : Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * (1 : ℤ))
          ((2 * α)⁻¹ + β * (1 : ℤ)))
          (fun x ↦ Real.exp (4 * Real.pi * w * (x - β * (1 : ℤ)))) ξ =
          if L < ξ then Real.exp (4 * Real.pi * w * ξ) * Real.exp (-4 * Real.pi * w * β)
          else 0 := by
        have hiff : ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * (1 : ℤ))
            ((2 * α)⁻¹ + β * (1 : ℤ)) ↔ L < ξ := by
          simp only [Int.cast_one, mul_one, Set.mem_Icc, L]
          exact ⟨fun ⟨h, _⟩ ↦ lt_of_le_of_ne (by linarith) hne3.symm,
            fun h ↦ ⟨by linarith, by linarith [hIoo.2, hβ]⟩⟩
        split_ifs with hlt
        · rw [Set.indicator_of_mem (hiff.mpr hlt), Int.cast_one, mul_one, ← Real.exp_add]
          congr 1; ring
        · exact Set.indicator_of_notMem (mt hiff.mp hlt) _
      have hp2 : Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * (2 : ℤ))
          ((2 * α)⁻¹ + β * (2 : ℤ)))
          (fun x ↦ Real.exp (4 * Real.pi * w * (x - β * (2 : ℤ)))) ξ = 0 :=
        Set.indicator_of_notMem (fun h : ξ ∈ Set.Icc _ _ ↦ by
          push_cast at h; linarith [h.1, hIoo.2, h2β, htwo]) _
      rw [hm2, hm1, h0, hp1, hp2]; split_ifs <;> ring
    have hexp : ∀ D : ℂ, D ≠ 0 →
        (Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * ξ) /
          ((Real.pi : ℂ) * Complex.exp (4 * Real.pi * w * ξ) * D) =
        D⁻¹ * Complex.exp (-2 * Real.pi * w * ξ) := fun D hD ↦ by
      rw [show 4 * (Real.pi : ℂ) * w * ξ = 2 * Real.pi * w * ξ + 2 * Real.pi * w * ξ by ring,
        Complex.exp_add, show -2 * (Real.pi : ℂ) * w * ξ = -(2 * Real.pi * w * ξ) by ring,
        Complex.exp_neg]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.exp_ne_zero _, hD]
    rw [cauchyDualSymbol_apply, Set.indicator_of_mem hIcc, cauchyCombSymbol_apply, hcomb]
    push_cast
    rcases lt_or_gt_of_ne hne2 with hlt_mL | hgt_mL
    · rw [Set.indicator_of_notMem
          (fun h : ξ ∈ Set.Ioo (-L) L ↦ absurd hlt_mL (not_lt_of_ge h.1.le)),
        Set.indicator_of_notMem
          (fun h : ξ ∈ Set.Ioo L (2 * α)⁻¹ ↦
            absurd (by linarith [h.1, hL0]) (not_lt_of_gt hlt_mL)),
        Set.indicator_of_mem (show ξ ∈ Set.Ioo (-(2 * α)⁻¹) (-L) from ⟨hIoo.1, hlt_mL⟩),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt_mL h),
        ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      have h1p : (1 : ℂ) + Complex.exp (4 * Real.pi * w * β) ≠ 0 := by
        rw [show 4 * (Real.pi : ℂ) * w * β = ((4 * Real.pi * w * β : ℝ) : ℂ) by
            push_cast; rfl,
          ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (by positivity [Real.exp_pos (4 * Real.pi * w * β)])
      have heq : ↑(Real.exp (4 * Real.pi * w * β)) + (1 : ℂ) + ↑(0 : ℝ) =
          1 + Complex.exp (4 * Real.pi * w * β) := by push_cast; ring
      rw [heq, hexp _ h1p]; simp
    · rcases lt_or_gt_of_ne hne3 with hlt_L | hgt_L
      · rw [Set.indicator_of_mem (show ξ ∈ Set.Ioo (-L) L from ⟨hgt_mL, hlt_L⟩),
          Set.indicator_of_notMem
            (fun h : ξ ∈ Set.Ioo L (2 * α)⁻¹ ↦ absurd h.1 (not_lt_of_gt hlt_L)),
          Set.indicator_of_notMem
            (fun h : ξ ∈ Set.Ioo (-(2 * α)⁻¹) (-L) ↦ absurd h.2 (not_lt_of_gt hgt_mL)),
          ite_eq_right_iff.mpr (fun h ↦ absurd hgt_mL (not_lt_of_gt h)),
          ite_eq_right_iff.mpr (fun h ↦ absurd hlt_L (not_lt_of_gt h))]
        have heq : ↑(0 : ℝ) + (1 : ℂ) + ↑(0 : ℝ) = 1 := by simp
        rw [heq, hexp 1 one_ne_zero]; simp
      · rw [Set.indicator_of_notMem
            (fun h : ξ ∈ Set.Ioo (-L) L ↦ absurd h.2 (not_lt_of_gt hgt_L)),
          Set.indicator_of_mem (show ξ ∈ Set.Ioo L (2 * α)⁻¹ from ⟨hgt_L, hIoo.2⟩),
          Set.indicator_of_notMem
            (fun h : ξ ∈ Set.Ioo (-(2 * α)⁻¹) (-L) ↦
              absurd (by linarith [h.2, hL0]) (not_lt_of_gt hgt_L)),
          ite_eq_right_iff.mpr (fun h ↦ by linarith),
          ite_eq_left_iff.mpr (fun h ↦ absurd hgt_L h)]
        have h1m : (1 : ℂ) + Complex.exp (-4 * Real.pi * w * β) ≠ 0 := by
          rw [show -4 * (Real.pi : ℂ) * w * β = ((-4 * Real.pi * w * β : ℝ) : ℂ) by
              push_cast; rfl,
            ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr (by positivity [Real.exp_pos (-4 * Real.pi * w * β)])
        have heq : ↑(0 : ℝ) + (1 : ℂ) + ↑(Real.exp (-4 * Real.pi * w * β)) =
            1 + Complex.exp (-4 * Real.pi * w * β) := by push_cast; ring
        rw [heq, hexp _ h1m]; simp
  · rw [cauchyDualSymbol_apply,
      Set.indicator_of_notMem
        (fun h : ξ ∈ Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹ ↦
          hIoo ⟨lt_of_le_of_ne h.1 hne1.symm, lt_of_le_of_ne h.2 hne4⟩),
      Set.indicator_of_notMem
        (fun h : ξ ∈ Set.Ioo (-L) L ↦
          hIoo ⟨by linarith [h.1, hL1], by linarith [h.2, hL1]⟩),
      Set.indicator_of_notMem
        (fun h : ξ ∈ Set.Ioo L (2 * α)⁻¹ ↦ hIoo ⟨by linarith [h.1, hL0], h.2⟩),
      Set.indicator_of_notMem
        (fun h : ξ ∈ Set.Ioo (-(2 * α)⁻¹) (-L) ↦ hIoo ⟨h.1, by linarith [h.2, hL0]⟩)]
    simp

/-- Section 3b explicit exponential formula for `canonicalDualWindowLp` when
`1 / 2 ≤ α * β` and `α * β ≤ 1`. -/
theorem coeFn_canonicalDualWindowLp_exp_of_half_le_mul {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hhalf : 1 / 2 ≤ α * β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    (⇑(canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
          (by simpa using hw.ne'))) : ℝ → ℂ) =ᵐ[volume]
      cauchyDualHalfExp α β w := by
  let L : ℝ := β - (2 * α)⁻¹
  let ε : ℝ := α⁻¹ - β
  have h2α_le : (2 * α)⁻¹ ≤ β := by rw [← one_div, div_le_iff₀ (mul_pos two_pos hα)]; linarith
  have hβ_le : β ≤ α⁻¹ := by rw [← one_div, le_div_iff₀ hα]; linarith
  have hL0 : 0 ≤ L := sub_nonneg.mpr h2α_le
  have hL1 : L ≤ (2 * α)⁻¹ := by
    have : α⁻¹ = (2 * α)⁻¹ + (2 * α)⁻¹ := by field_simp [hα.ne']; ring
    dsimp only [L]; linarith
  have hε_eq : 2 * L = β - ε := by dsimp only [L, ε]; field_simp [hα.ne']; ring
  have hmid_hi : L = β / 2 - ε / 2 := by dsimp only [L, ε]; field_simp [hα.ne']; ring
  have htop_hi : (2 * α)⁻¹ = β / 2 + ε / 2 := by dsimp only [ε]; field_simp [hα.ne']; ring
  have hsin_diff : ∀ (c d t : ℝ),
      (Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w) * (c + d : ℝ)) -
        Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w) * (c - d : ℝ))) /
        (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w)) =
      Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w) * c) *
        (Complex.sin (((Real.pi * (2 * d) : ℝ) : ℂ) * ((t : ℂ) + Complex.I * w)) /
          ((Real.pi : ℂ) * ((t : ℂ) + Complex.I * w))) := fun c d t ↦ by
    let z : ℂ := (t : ℂ) + Complex.I * w
    have hz : z ≠ 0 := fun h0 ↦ by have him := congrArg Complex.im h0; simp [z, hw.ne'] at him
    let θ : ℂ := ((Real.pi * (2 * d) : ℝ) : ℂ) * z
    rw [show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z * (c + d : ℝ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z * c) * Complex.exp (θ * Complex.I) by
      rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast; ring,
      show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z * (c - d : ℝ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z * c) * Complex.exp (-(θ * Complex.I)) by
      rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast; ring,
      show Complex.sin (((Real.pi * (2 * d) : ℝ) : ℂ) * ((t : ℂ) + Complex.I * w)) =
        (Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) * Complex.I / 2 by
      change Complex.sin θ = _; rw [Complex.sin, neg_mul]]
    dsimp only [z]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero, hz]
    simp only [Complex.I_sq]; ring
  refine (coeFn_canonicalDualWindowLp_cauchyKernelLp_ae hα hβ hαβ hw).trans
    (.of_forall fun t ↦ ?_)
  rw [cauchyDualHalfExp_apply]; dsimp only; rw [← sinShiftPos_apply]; congr 1
  have hFour : 𝓕⁻ (cauchyDualSymbol α β w) t =
      𝓕⁻ (Set.indicator (Set.Ioo (-L) L) (fun x ↦ Complex.exp (-2 * Real.pi * w * x))) t +
      (1 + Complex.exp (-4 * Real.pi * w * β))⁻¹ *
        𝓕⁻ (Set.indicator (Set.Ioo L (2 * α)⁻¹) (fun x ↦ Complex.exp (-2 * Real.pi * w * x))) t +
      (1 + Complex.exp (4 * Real.pi * w * β))⁻¹ *
        𝓕⁻ (Set.indicator (Set.Ioo (-(2 * α)⁻¹) (-L))
          (fun x ↦ Complex.exp (-2 * Real.pi * w * x))) t := by
    rw [Real.fourierInv_eq']
    let f₁ : ℝ → ℂ := fun ξ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
      Set.indicator (Set.Ioo (-L) L) (fun x ↦ Complex.exp (-2 * Real.pi * w * x)) ξ
    let f₂ : ℝ → ℂ := fun ξ ↦ (1 + Complex.exp (-4 * Real.pi * w * β))⁻¹ *
      (Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
        Set.indicator (Set.Ioo L (2 * α)⁻¹) (fun x ↦ Complex.exp (-2 * Real.pi * w * x)) ξ)
    let f₃ : ℝ → ℂ := fun ξ ↦ (1 + Complex.exp (4 * Real.pi * w * β))⁻¹ *
      (Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
        Set.indicator (Set.Ioo (-(2 * α)⁻¹) (-L))
          (fun x ↦ Complex.exp (-2 * Real.pi * w * x)) ξ)
    have hcongr_int : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
          cauchyDualSymbol α β w ξ) =ᵐ[volume] fun ξ : ℝ ↦ f₁ ξ + f₂ ξ + f₃ ξ := by
      filter_upwards [cauchyDualSymbol_ae_eq_of_half_le_mul hα hβ hhalf hαβ] with ξ hξ
      dsimp only [f₁, f₂, f₃]
      rw [hξ, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    have i1 : Integrable f₁ volume := integrable_exp_mul_indicator_Ioo (-L) L w t
    have i2 : Integrable f₂ volume :=
      (integrable_exp_mul_indicator_Ioo L (2 * α)⁻¹ w t).const_mul _
    have i3 : Integrable f₃ volume :=
      (integrable_exp_mul_indicator_Ioo (-(2 * α)⁻¹) (-L) w t).const_mul _
    have i12 : Integrable (fun ξ ↦ f₁ ξ + f₂ ξ) volume := i1.add i2
    rw [integral_congr_ae hcongr_int, integral_add i12 i3, integral_add i1 i2]
    dsimp only [f₁, f₂, f₃]
    rw [integral_const_mul, integral_const_mul, Real.fourierInv_eq', Real.fourierInv_eq',
      Real.fourierInv_eq']
  have hmid :
      𝓕⁻ (Set.indicator (Set.Ioo (-L) L) (fun x ↦ Complex.exp (-2 * Real.pi * w * x))) t =
      Complex.sin (((Real.pi * (β - ε) : ℝ) : ℂ) * ((t : ℂ) + Complex.I * w)) /
        ((Real.pi : ℂ) * ((t : ℂ) + Complex.I * w)) := by
    rw [fourierInv_indicator_Ioo_exp (by linarith) hw t]
    have hs := hsin_diff 0 L t; simp only [zero_add, zero_sub] at hs
    rw [hs, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hε_eq]
  have hhi : 𝓕⁻ (Set.indicator (Set.Ioo L (2 * α)⁻¹)
        (fun x ↦ Complex.exp (-2 * Real.pi * w * x))) t =
      Complex.exp (-(Real.pi * w * β : ℝ) + Real.pi * Complex.I * β * t) *
        (Complex.sin (((Real.pi * ε : ℝ) : ℂ) * ((t : ℂ) + Complex.I * w)) /
          ((Real.pi : ℂ) * ((t : ℂ) + Complex.I * w))) := by
    rw [fourierInv_indicator_Ioo_exp hL1 hw t]
    have hs := hsin_diff (β / 2) (ε / 2) t
    rw [← hmid_hi, ← htop_hi, show 2 * (ε / 2) = ε by ring] at hs
    rw [hs]; congr 2; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hlo : 𝓕⁻ (Set.indicator (Set.Ioo (-(2 * α)⁻¹) (-L))
        (fun x ↦ Complex.exp (-2 * Real.pi * w * x))) t =
      Complex.exp ((Real.pi * w * β : ℝ) - Real.pi * Complex.I * β * t) *
        (Complex.sin (((Real.pi * ε : ℝ) : ℂ) * ((t : ℂ) + Complex.I * w)) /
          ((Real.pi : ℂ) * ((t : ℂ) + Complex.I * w))) := by
    rw [fourierInv_indicator_Ioo_exp (by linarith) hw t]
    have hs := hsin_diff (-β / 2) (ε / 2) t
    rw [show -β / 2 + ε / 2 = -L by linarith, show -β / 2 - ε / 2 = -(2 * α)⁻¹ by linarith,
      show 2 * (ε / 2) = ε by ring] at hs
    rw [hs]; congr 2; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [hFour, hmid, hhi, hlo]; dsimp only [ε]; ring

/-- **Theorem 1.2 (`\label{main2}`, explicit dual window $\gamma$ for $\alpha\beta \ge 1/2$)**:
for $\alpha, \beta, w > 0$ with $1/2 \le \alpha\beta \le 1$, `(canonicalDualWindowLp hf : ℝ → ℂ)`
equals `cauchyDualHalf α β w` almost everywhere. -/
theorem coeFn_canonicalDualWindowLp_of_half_le_mul {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hhalf : 1 / 2 ≤ α * β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    (⇑(canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
          (by simpa using hw.ne'))) : ℝ → ℂ) =ᵐ[volume]
      cauchyDualHalf α β w :=
  (coeFn_canonicalDualWindowLp_exp_of_half_le_mul hα hβ hhalf hαβ hw).trans
    (.of_forall (cauchyDualHalfExp_eq_cauchyDualHalf α β w))

end Papers.arxiv_2212_08915

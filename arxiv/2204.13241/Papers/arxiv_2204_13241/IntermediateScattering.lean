module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13241.Diffraction

/-!
# Intermediate Scattering Functions, Stretched Exponentials, Tracer Subsets, and Dispersion

Formalization (under standard Lean axioms) of single- and multi-species intermediate scattering
functions (ISFs), normalized ISFs, Kohlrausch--Williams--Watts (KWW) stretched-exponential models
and Siegert contrast scaling, isotope-tracer subset reductions, and quartic hydrodynamic-to-cage
dispersion relations in `namespace Papers.arxiv_2204_13241` from Shaswat Mohanty, Christopher B.
Cooper, Hui Wang, Mengning Liang, and Wei Cai, *Computational Approaches to Model X-ray Photon
Correlation Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`, Section 2.3 and Section 4.4).

## Main declarations

- **Intermediate scattering functions**: `pureIntermediateScattering`,
  `pureIntermediateScattering_def`, `pureIntermediateScattering_zero_measure`,
  `intermediateScattering`, `intermediateScattering_def`, `intermediateScattering_zero_measure`,
  `intermediateScattering_zero_fn`, `normalizedIntermediateScattering`,
  `normalizedIntermediateScattering_def`, `pureIntermediateScattering_eq_amplitude_corr`,
  `pureIntermediateScattering_zero`, `intermediateScattering_eq_electronAmplitude_corr`,
  `intermediateScattering_zero`, `intermediateScattering_eq_pureIntermediateScattering`,
  `normalizedIntermediateScattering_zero`,
  `normalizedIntermediateScattering_eq_electronAmplitude_ratio`.
- **KWW stretched-exponential & Siegert decay**: `stretchedExponentialISF`,
  `stretchedExponentialISF_def`, `stretchedExponentialISF_pos`, `stretchedExponentialISF_zero_tau`,
  `stretchedExponentialISF_zero_rate`, `stretchedExponentialISF_one_gamma`,
  `siegert_g2_stretchedExponentialISF`, `siegert_normalized_ratio_exp_neg`,
  `siegert_exp_neg_two_lt_exp_neg`.
- **Isotope-tracer subset reductions**: `tracer_electronStructureAmplitude_eq`,
  `tracer_formFactorSqSum_eq`, `tracer_structureFactor_eq_pureStructureFactor`,
  `tracer_intermediateScattering_eq_pureIntermediateScattering`.
- **Quartic dispersion & low-$q$ diffusivity limit**: `quarticDispersion`, `quarticDispersion_def`,
  `quarticDispersion_zero`, `quarticDispersion_zero_quartic`,
  `quarticDispersion_linearIsometryEquiv`, `quarticDispersion_div_norm_sq`,
  `tendsto_quarticDispersion_div_norm_sq`.
-/

public section

open Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2204_13241

/-! ### 1. Intermediate Scattering Functions and Stretched-Exponential Decay -/

section ISFDefs

variable {N : ℕ} (μ_t : Measure ℝ) (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
  (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) (τ : ℝ)

/-- Single-species intermediate scattering function $\tilde{F}(\bm{q}, \tau)$. -/
noncomputable def pureIntermediateScattering : ℂ :=
  (1 / (N : ℂ)) * ⨍ t, (∑ i : Fin N, ∑ j : Fin N,
    Complex.exp (-Complex.I * ↑(inner ℝ q (r t i - r (t + τ) j)))) ∂μ_t

theorem pureIntermediateScattering_def :
    pureIntermediateScattering μ_t r q τ =
      (1 / (N : ℂ)) * ⨍ t, (∑ i : Fin N, ∑ j : Fin N,
        Complex.exp (-Complex.I * ↑(inner ℝ q (r t i - r (t + τ) j)))) ∂μ_t := by
  unfold pureIntermediateScattering; rfl

@[simp] theorem pureIntermediateScattering_zero_measure :
    pureIntermediateScattering 0 r q τ = 0 := by simp [pureIntermediateScattering_def]

/-- Multi-species intermediate scattering function $F(\bm{q}, \tau)$. -/
noncomputable def intermediateScattering : ℂ :=
  (⨍ t, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
    Complex.exp (-Complex.I * ↑(inner ℝ q (r t i - r (t + τ) j)))) ∂μ_t) /
    (formFactorSqSum f q : ℂ)

theorem intermediateScattering_def :
    intermediateScattering μ_t f r q τ =
      (⨍ t, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q (r t i - r (t + τ) j)))) ∂μ_t) /
        (formFactorSqSum f q : ℂ) := by
  unfold intermediateScattering; rfl

@[simp] theorem intermediateScattering_zero_measure :
    intermediateScattering 0 f r q τ = 0 := by simp [intermediateScattering_def]

@[simp] theorem intermediateScattering_zero_fn :
    intermediateScattering μ_t (fun _ _ ↦ (0 : ℝ)) r q τ = 0 := by
  simp [intermediateScattering_def, formFactorSqSum_def]

/-- Normalized intermediate scattering function $\hat{F}(\bm{q}, \tau)$. -/
noncomputable def normalizedIntermediateScattering : ℂ :=
  intermediateScattering μ_t f r q τ / intermediateScattering μ_t f r q 0

theorem normalizedIntermediateScattering_def :
    normalizedIntermediateScattering μ_t f r q τ =
      intermediateScattering μ_t f r q τ / intermediateScattering μ_t f r q 0 := by
  unfold normalizedIntermediateScattering; rfl

private lemma double_sum_two_time_eq_mul_conj (r₁ r₂ : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin N, ∑ j : Fin N,
      (f i q : ℂ) * (f j q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r₁ i - r₂ j)))) =
      electronStructureAmplitude f r₁ q * starRingEnd ℂ (electronStructureAmplitude f r₂ q) := by
  rw [star_electronStructureAmplitude, electronStructureAmplitude_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * ↑(inner ℝ q (r₁ i - r₂ j))) =
      Complex.exp (-Complex.I * ↑(inner ℝ q (r₁ i))) *
        Complex.exp (Complex.I * ↑(inner ℝ q (r₂ j))) := by
    rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]; congr 1; ring
  rw [hexp]; ring

/-- Factorization of `pureIntermediateScattering` through `atomicStructureAmplitude`. -/
theorem pureIntermediateScattering_eq_amplitude_corr :
    pureIntermediateScattering μ_t r q τ = (1 / (N : ℂ)) * ⨍ t,
      atomicStructureAmplitude (r t) q *
        starRingEnd ℂ (atomicStructureAmplitude (r (t + τ)) q) ∂μ_t := by
  have hterm : ∀ t : ℝ, (∑ i : Fin N, ∑ j : Fin N,
      Complex.exp (-Complex.I * ↑(inner ℝ q (r t i - r (t + τ) j)))) =
      atomicStructureAmplitude (r t) q *
        starRingEnd ℂ (atomicStructureAmplitude (r (t + τ)) q) := fun t ↦ by
    have h1 := double_sum_two_time_eq_mul_conj (fun _ _ ↦ (1 : ℝ)) q (r t) (r (t + τ))
    have hunit : ∀ r' : Fin N → EuclideanSpace ℝ (Fin 3),
        electronStructureAmplitude (fun _ _ ↦ (1 : ℝ)) r' q = atomicStructureAmplitude r' q :=
      fun r' ↦ by simp [electronStructureAmplitude_def, atomicStructureAmplitude_def]
    simpa [hunit] using h1
  rw [pureIntermediateScattering_def]; simp_rw [hterm]

/-- At zero lag `τ = 0`, `pureIntermediateScattering` equals time-averaged `pureStructureFactor`. -/
theorem pureIntermediateScattering_zero :
    pureIntermediateScattering μ_t r q 0 = ↑(⨍ t, pureStructureFactor (r t) q ∂μ_t) := by
  rw [pureIntermediateScattering_def, ← average_const_mul]
  rw [show (fun t : ℝ ↦ (1 / (N : ℂ)) * ∑ i : Fin N, ∑ j : Fin N,
      Complex.exp (-Complex.I * ↑(inner ℝ q (r t i - r (t + 0) j)))) =
      fun t ↦ (pureStructureFactor (r t) q : ℂ) from
    funext fun t ↦ by rw [add_zero, ← ofReal_pureStructureFactor_eq_double_sum]]
  exact integral_complex_ofReal

/-- **Electron Structure-Amplitude Correlation Formula**. -/
theorem intermediateScattering_eq_electronAmplitude_corr :
    intermediateScattering μ_t f r q τ =
      (⨍ t, electronStructureAmplitude f (r t) q *
          starRingEnd ℂ (electronStructureAmplitude f (r (t + τ)) q) ∂μ_t) /
        (formFactorSqSum f q : ℂ) := by
  rw [intermediateScattering_def]; simp_rw [double_sum_two_time_eq_mul_conj]

/-- Zero-lag static structure-factor identity for `intermediateScattering`. -/
theorem intermediateScattering_zero :
    intermediateScattering μ_t f r q 0 = ↑(⨍ t, structureFactor f (r t) q ∂μ_t) := by
  rw [intermediateScattering_def, div_eq_mul_inv, ← average_mul_const]
  rw [show (fun t : ℝ ↦ (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
      Complex.exp (-Complex.I * ↑(inner ℝ q (r t i - r (t + 0) j)))) *
      (formFactorSqSum f q : ℂ)⁻¹) = fun t ↦ (structureFactor f (r t) q : ℂ) from
    funext fun t ↦ by rw [add_zero, ← div_eq_mul_inv, ← ofReal_structureFactor_eq_double_sum]]
  exact integral_complex_ofReal

end ISFDefs

/-- Single-species reduction of `intermediateScattering` when `0 < N` and `∀ i, f i q = f₀ ≠ 0`. -/
theorem intermediateScattering_eq_pureIntermediateScattering {N : ℕ} (μ_t : Measure ℝ)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    {q : EuclideanSpace ℝ (Fin 3)} {f₀ : ℝ} (hN : 0 < N) (hf₀ : f₀ ≠ 0)
    (hf : ∀ i : Fin N, f i q = f₀) (τ : ℝ) :
    intermediateScattering μ_t f r q τ = pureIntermediateScattering μ_t r q τ := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hf₀_sq : (f₀ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hf₀)
  have hnum : (fun t : ℝ ↦ electronStructureAmplitude f (r t) q *
        starRingEnd ℂ (electronStructureAmplitude f (r (t + τ)) q)) =
      fun t ↦ (f₀ : ℂ) ^ 2 * (atomicStructureAmplitude (r t) q *
        starRingEnd ℂ (atomicStructureAmplitude (r (t + τ)) q)) := funext fun t ↦ by
    rw [electronStructureAmplitude_const (r t) hf, electronStructureAmplitude_const (r (t + τ)) hf,
      map_mul, Complex.conj_ofReal]; ring
  have hden : (formFactorSqSum f q : ℂ) = (N : ℂ) * (f₀ : ℂ) ^ 2 := by
    rw [formFactorSqSum_def]; simp [hf]
  rw [intermediateScattering_eq_electronAmplitude_corr,
    pureIntermediateScattering_eq_amplitude_corr,
    hnum, average_const_mul, hden, one_div_mul_eq_div]
  exact (div_eq_div_iff (mul_ne_zero hN_ne hf₀_sq) hN_ne).mpr (by ring)

/-- Normalization at zero lag: `normalizedIntermediateScattering μ_t f r q 0 = 1`. -/
theorem normalizedIntermediateScattering_zero {N : ℕ} {μ_t : Measure ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3)} (hF₀ : intermediateScattering μ_t f r q 0 ≠ 0) :
    normalizedIntermediateScattering μ_t f r q 0 = 1 := by
  rw [normalizedIntermediateScattering_def, div_self hF₀]

/-- Cancellation of form-factor normalization in `normalizedIntermediateScattering`. -/
theorem normalizedIntermediateScattering_eq_electronAmplitude_ratio {N : ℕ} (μ_t : Measure ℝ)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    {q : EuclideanSpace ℝ (Fin 3)} (hf : ∃ j : Fin N, f j q ≠ 0) (τ : ℝ) :
    normalizedIntermediateScattering μ_t f r q τ =
      (⨍ t, electronStructureAmplitude f (r t) q *
          starRingEnd ℂ (electronStructureAmplitude f (r (t + τ)) q) ∂μ_t) /
        ↑(⨍ t, scatteringIntensity f (r t) q ∂μ_t) := by
  have hC : (formFactorSqSum f q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (formFactorSqSum_ne_zero_iff.mpr hf)
  have hzero : (⨍ t, electronStructureAmplitude f (r t) q *
        starRingEnd ℂ (electronStructureAmplitude f (r (t + 0)) q) ∂μ_t) =
      ↑(⨍ t, scatteringIntensity f (r t) q ∂μ_t) := by
    rw [show (fun t : ℝ ↦ electronStructureAmplitude f (r t) q *
          starRingEnd ℂ (electronStructureAmplitude f (r (t + 0)) q)) =
        fun t ↦ (scatteringIntensity f (r t) q : ℂ) from
      funext fun t ↦ by rw [add_zero, ← ofReal_scatteringIntensity_eq_mul_conj]]
    exact integral_complex_ofReal
  rw [normalizedIntermediateScattering_def, intermediateScattering_eq_electronAmplitude_corr,
    intermediateScattering_eq_electronAmplitude_corr, hzero, div_div_div_cancel_right₀ hC]

/-- KWW stretched-exponential ISF model `exp(-((Γ * τ) ^ γ))`. -/
noncomputable def stretchedExponentialISF (Γ γ τ : ℝ) : ℝ := Real.exp (-((Γ * τ) ^ γ))

theorem stretchedExponentialISF_def (Γ γ τ : ℝ) :
    stretchedExponentialISF Γ γ τ = Real.exp (-((Γ * τ) ^ γ)) := by
  unfold stretchedExponentialISF; rfl

/-- `stretchedExponentialISF` is everywhere strictly positive. -/
theorem stretchedExponentialISF_pos (Γ γ τ : ℝ) : 0 < stretchedExponentialISF Γ γ τ := by
  rw [stretchedExponentialISF_def]; exact Real.exp_pos _

/-- For `0 < γ`, `stretchedExponentialISF Γ γ 0 = 1`. -/
theorem stretchedExponentialISF_zero_tau (Γ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    stretchedExponentialISF Γ γ 0 = 1 := by
  rw [stretchedExponentialISF_def, mul_zero, Real.zero_rpow hγ.ne', neg_zero, Real.exp_zero]

/-- For `0 < γ`, `stretchedExponentialISF 0 γ τ = 1`. -/
theorem stretchedExponentialISF_zero_rate {γ : ℝ} (hγ : 0 < γ) (τ : ℝ) :
    stretchedExponentialISF 0 γ τ = 1 := by
  rw [stretchedExponentialISF_def, zero_mul, Real.zero_rpow hγ.ne', neg_zero, Real.exp_zero]

/-- At unit stretching exponent `γ = 1`, `stretchedExponentialISF` reduces to `exp(-(Γ * τ))`. -/
@[simp] theorem stretchedExponentialISF_one_gamma (Γ τ : ℝ) :
    stretchedExponentialISF Γ 1 τ = Real.exp (-(Γ * τ)) := by
  rw [stretchedExponentialISF_def, Real.rpow_one]

/-- **Stretched-Exponential Intensity Autocorrelation**. -/
theorem siegert_g2_stretchedExponentialISF (β₀ Γ γ τ : ℝ) :
    1 + β₀ * ‖(stretchedExponentialISF Γ γ τ : ℂ)‖ ^ 2 =
      1 + β₀ * Real.exp (-2 * (Γ * τ) ^ γ) := by
  rw [stretchedExponentialISF_def, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
  congr 3; ring

/-- For `β₀ ≠ 0`, normalizing the single-exponential Siegert autocorrelation
`1 + β₀ * ‖stretchedExponentialISF Γ 1 τ‖ ^ 2` by subtracting `1` and dividing by `β₀` yields
`Real.exp (-2 * Γ * τ)`. -/
theorem siegert_normalized_ratio_exp_neg {β₀ : ℝ} (hβ : β₀ ≠ 0) (Γ τ : ℝ) :
    (1 + β₀ * ‖(stretchedExponentialISF Γ 1 τ : ℂ)‖ ^ 2 - 1) / β₀ = Real.exp (-2 * Γ * τ) := by
  rw [siegert_g2_stretchedExponentialISF, Real.rpow_one]; field_simp [hβ]; ring

/-- For `0 < Γ` and `0 < τ`, `Real.exp (-2 * Γ * τ) < Real.exp (-Γ * τ)`. -/
theorem siegert_exp_neg_two_lt_exp_neg {Γ τ : ℝ} (hΓ : 0 < Γ) (hτ : 0 < τ) :
    Real.exp (-2 * Γ * τ) < Real.exp (-Γ * τ) := by
  rw [Real.exp_lt_exp]; nlinarith [mul_pos hΓ hτ]

/-! ### 2. Isotope-Tracer Subset Reductions -/

section TracerSubset

variable {N M_tr : ℕ} (e : Fin M_tr ↪ Fin N) {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
  {q : EuclideanSpace ℝ (Fin 3)} {f₀ : ℝ}

/-- **Isotope-Tracer Structure Amplitude Reduction**: if `e` selects
tracer atoms all having form factor `f₀` at `q`, while non-tracer atoms satisfy `f i q = 0`, then
`electronStructureAmplitude f r q = f₀ * atomicStructureAmplitude (r ∘ e) q`. -/
theorem tracer_electronStructureAmplitude_eq (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (hf_tr : ∀ k : Fin M_tr, f (e k) q = f₀)
    (hf_bg : ∀ i : Fin N, i ∉ Finset.map e Finset.univ → f i q = 0) :
    electronStructureAmplitude f r q = (f₀ : ℂ) * atomicStructureAmplitude (r ∘ e) q := by
  rw [electronStructureAmplitude_def,
    ← Finset.sum_subset (Finset.subset_univ (Finset.map e Finset.univ)), Finset.sum_map,
    atomicStructureAmplitude_def, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [hf_tr k]; rfl
  · intro i _ hi; rw [hf_bg i hi, Complex.ofReal_zero, zero_mul]

/-- Sum of squared form factors for an isotope-tracer subset `e : Fin M_tr ↪ Fin N`. -/
theorem tracer_formFactorSqSum_eq (hf_tr : ∀ k : Fin M_tr, f (e k) q = f₀)
    (hf_bg : ∀ i : Fin N, i ∉ Finset.map e Finset.univ → f i q = 0) :
    formFactorSqSum f q = (M_tr : ℝ) * f₀ ^ 2 := by
  rw [formFactorSqSum_def,
    ← Finset.sum_subset (Finset.subset_univ (Finset.map e Finset.univ)), Finset.sum_map]
  · simp [hf_tr]
  · intro i _ hi; rw [hf_bg i hi, sq, zero_mul]

/-- **Isotope-Tracer Static Structure Factor Reduction**: for `0 < M_tr` tracer atoms
with common nonzero form factor `f₀ ≠ 0` at `q` and non-scattering background atoms,
`structureFactor f r q = pureStructureFactor (r ∘ e) q`. -/
theorem tracer_structureFactor_eq_pureStructureFactor (hM : 0 < M_tr)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hf₀ : f₀ ≠ 0)
    (hf_tr : ∀ k : Fin M_tr, f (e k) q = f₀)
    (hf_bg : ∀ i : Fin N, i ∉ Finset.map e Finset.univ → f i q = 0) :
    structureFactor f r q = pureStructureFactor (r ∘ e) q := by
  have hM_ne : (M_tr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [structureFactor_def, scatteringIntensity_eq_norm_sq,
    tracer_electronStructureAmplitude_eq e r hf_tr hf_bg,
    tracer_formFactorSqSum_eq e hf_tr hf_bg, pureStructureFactor_def, norm_mul,
    Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, one_div_mul_eq_div]
  exact (div_eq_div_iff (mul_ne_zero hM_ne (pow_ne_zero 2 hf₀)) hM_ne).mpr (by ring)

/-- **Isotope-Tracer Intermediate Scattering Reduction**: for
`0 < M_tr` tracer atoms `e : Fin M_tr ↪ Fin N` with common nonzero form factor `f₀ ≠ 0` at `q` and
non-scattering background atoms, `intermediateScattering μ_t f r q τ` reduces identically to
`pureIntermediateScattering μ_t (fun t ↦ r t ∘ e) q τ`. -/
theorem tracer_intermediateScattering_eq_pureIntermediateScattering (hM : 0 < M_tr)
    (μ_t : Measure ℝ) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (hf₀ : f₀ ≠ 0)
    (hf_tr : ∀ k : Fin M_tr, f (e k) q = f₀)
    (hf_bg : ∀ i : Fin N, i ∉ Finset.map e Finset.univ → f i q = 0) (τ : ℝ) :
    intermediateScattering μ_t f r q τ =
      pureIntermediateScattering μ_t (fun t ↦ r t ∘ e) q τ := by
  have hM_ne : (M_tr : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hf₀_sq : (f₀ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hf₀)
  have hnum : (fun t : ℝ ↦ electronStructureAmplitude f (r t) q *
        starRingEnd ℂ (electronStructureAmplitude f (r (t + τ)) q)) =
      fun t ↦ (f₀ : ℂ) ^ 2 * (atomicStructureAmplitude (r t ∘ e) q *
        starRingEnd ℂ (atomicStructureAmplitude (r (t + τ) ∘ e) q)) := by
    ext t
    rw [tracer_electronStructureAmplitude_eq e (r t) hf_tr hf_bg,
      tracer_electronStructureAmplitude_eq e (r (t + τ)) hf_tr hf_bg,
      map_mul, Complex.conj_ofReal]; ring
  rw [intermediateScattering_eq_electronAmplitude_corr,
    pureIntermediateScattering_eq_amplitude_corr, hnum, average_const_mul,
    tracer_formFactorSqSum_eq e hf_tr hf_bg, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, one_div_mul_eq_div]
  exact (div_eq_div_iff (mul_ne_zero hM_ne hf₀_sq) hM_ne).mpr (by ring)

end TracerSubset

/-! ### 3. Quartic Dispersion Relation and Low-$q$ Diffusivity Limit -/

/-- Quartic dispersion relation $\Gamma(\bm{q}) = D\lvert\bm{q}\rvert^2 + D_2\lvert\bm{q}\rvert^4$.
-/
noncomputable def quarticDispersion (D D₂ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  D * ‖q‖ ^ 2 + D₂ * ‖q‖ ^ 4

theorem quarticDispersion_def (D D₂ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    quarticDispersion D D₂ q = D * ‖q‖ ^ 2 + D₂ * ‖q‖ ^ 4 := by
  unfold quarticDispersion; rfl

@[simp] theorem quarticDispersion_zero (D D₂ : ℝ) : quarticDispersion D D₂ 0 = 0 := by
  simp [quarticDispersion_def]

@[simp] theorem quarticDispersion_zero_quartic (D : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    quarticDispersion D 0 q = diffusiveDecayRate D q := by
  simp [quarticDispersion_def, diffusiveDecayRate_def]

/-- Orthogonal invariance of `quarticDispersion` under linear isometric equivalences. -/
@[simp] theorem quarticDispersion_linearIsometryEquiv (D D₂ : ℝ)
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) :
    quarticDispersion D D₂ (U q) = quarticDispersion D D₂ q := by
  simp [quarticDispersion_def, U.norm_map]

/-- For every nonzero wavevector `q ≠ 0`,
`quarticDispersion D D₂ q / ‖q‖ ^ 2 = D + D₂ * ‖q‖ ^ 2`. -/
theorem quarticDispersion_div_norm_sq (D D₂ : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0) :
    quarticDispersion D D₂ q / ‖q‖ ^ 2 = D + D₂ * ‖q‖ ^ 2 := by
  have hnorm : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [quarticDispersion_def]; field_simp [hnorm]

/-- **Low-$q$ Diffusivity Extraction Limit**: dividing `quarticDispersion D D₂ q` by `‖q‖ ^ 2`
converges to the tracer diffusion constant `D` as `q → 0` through nonzero wavevectors
(`𝓝[≠] 0`). -/
theorem tendsto_quarticDispersion_div_norm_sq (D D₂ : ℝ) :
    Tendsto (fun q : EuclideanSpace ℝ (Fin 3) ↦ quarticDispersion D D₂ q / ‖q‖ ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds D) := by
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ D + D₂ * ‖q‖ ^ 2) := by fun_prop
  have htend : Tendsto (fun q : EuclideanSpace ℝ (Fin 3) ↦ D + D₂ * ‖q‖ ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds D) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (quarticDispersion_div_norm_sq D D₂ hq).symm

end Papers.arxiv_2204_13241

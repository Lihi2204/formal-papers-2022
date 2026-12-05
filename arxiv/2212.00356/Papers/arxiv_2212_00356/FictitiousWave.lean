module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, Rune Mittet,
   "Controlled-source electromagnetic modelling using high order finite-difference time-domain
   method on a nonuniform grid", arXiv:2212.00356, https://arxiv.org/abs/2212.00356, DOI:
   https://doi.org/10.1190/geo2022-0134.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_00356.MaxwellDomains

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Domain Maxwell Systems, Green's Functions, and Fictitious Wave Transform (`arXiv:2212.00356`)

Formalizes the time-domain quasi-static diffusive and fictitious wave Maxwell equations, their
exact equivalence with the frequency-domain Maxwell systems under the time-harmonic ansatz
$\partial_t \leftrightarrow -i\omega$, Green's function recovery from transformed wave-domain
fields, exponential tail convergence and steady-state convergence of the time-to-frequency
fictitious wave transform, and an explicit nonzero plane-wave solution witnessing joint
non-vacuity.

## Main declarations

* `Papers.arxiv_2212_00356.complexTimeDeriv`, `Papers.arxiv_2212_00356.HasTimeDerivAt`,
  `Papers.arxiv_2212_00356.IsTimeDiffusiveMaxwell`,
  `Papers.arxiv_2212_00356.IsTimeWaveMaxwell`, `Papers.arxiv_2212_00356.timeHarmonicField`,
  `Papers.arxiv_2212_00356.isTimeDiffusiveMaxwell_timeHarmonic_iff`,
  `Papers.arxiv_2212_00356.isTimeWaveMaxwell_timeHarmonic_iff`: time-domain diffusive and
  fictitious wave Maxwell systems and time-harmonic Fourier equivalence.
* `Papers.arxiv_2212_00356.greenEJ_eq_wave`, `Papers.arxiv_2212_00356.greenHJ_eq_wave`:
  recovery of diffusive electrical and magnetic Green's functions from wave-domain fields.
* `Papers.arxiv_2212_00356.fictitiousWaveTransform`,
  `Papers.arxiv_2212_00356.norm_fictitiousWaveTransform_sub_le`,
  `Papers.arxiv_2212_00356.exists_tendsto_fictitiousWaveTransform`: finite-horizon fictitious
  wave transform, exponential tail convergence bound, and steady-state convergence.
* `Papers.arxiv_2212_00356.planeWaveE`, `Papers.arxiv_2212_00356.planeWaveH`,
  `Papers.arxiv_2212_00356.planeWave_isFreqDiffusiveMaxwell`,
  `Papers.arxiv_2212_00356.planeWave_isFreqWaveMaxwell`,
  `Papers.arxiv_2212_00356.planeWave_ne_zero`: explicit nonzero plane-wave solution witnessing
  joint non-vacuity.

## Source correspondence

Formalizes Section 2 (`eq:time`, time-domain fictitious wave system, `eq:dtft`, Green's function
recovery eq. (7), and Subsection 2.4 steady-state convergence remarks) of `HFD_CSEM_NUgrid.tex`
(`arXiv:2212.00356`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open MeasureTheory intervalIntegral

namespace Papers.arxiv_2212_00356

/-! ### Time-Domain Maxwell Systems and Time-Harmonic Substitution -/

/-- Time derivative `∂_t F(x, t)` of a 3D space-time complex vector field. -/
noncomputable def complexTimeDeriv (F : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (k : Fin 3) : ℂ :=
  deriv (fun τ : ℝ ↦ F x τ k) t

theorem complexTimeDeriv_def (F : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (k : Fin 3) :
    complexTimeDeriv F x t k = deriv (fun τ : ℝ ↦ F x τ k) t := rfl

/-- Predicate stating that every component `F x (·) k` is time-differentiable at `t`. -/
def HasTimeDerivAt (F : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  ∀ k : Fin 3, DifferentiableAt ℝ (fun τ : ℝ ↦ F x τ k) t

theorem hasTimeDerivAt_iff (F : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasTimeDerivAt F x t ↔ ∀ k : Fin 3, DifferentiableAt ℝ (fun τ : ℝ ↦ F x τ k) t := Iff.rfl

/-- Time-domain quasi-static diffusive Maxwell equations (`eq:time`):
`∇ × E + μ ∂_t H = -M` and `-∇ × H + σ E = -J`. -/
def IsTimeDiffusiveMaxwell (μ : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ)
    (E H M J : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ) : Prop :=
  (∀ x t, HasAxisDerivsAt (fun y ↦ E y t) x) ∧
  (∀ x t, HasAxisDerivsAt (fun y ↦ H y t) x) ∧
  (∀ x t, HasTimeDerivAt H x t) ∧
  (∀ x t, complexCurl (fun y ↦ E y t) x + (μ : ℂ) • complexTimeDeriv H x t = -M x t) ∧
  (∀ x t, -complexCurl (fun y ↦ H y t) x + (σ.map Complex.ofReal) *ᵥ E x t = -J x t)

theorem isTimeDiffusiveMaxwell_iff (μ : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ)
    (E H M J : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ) :
    IsTimeDiffusiveMaxwell μ σ E H M J ↔
      (∀ x t, HasAxisDerivsAt (fun y ↦ E y t) x) ∧
      (∀ x t, HasAxisDerivsAt (fun y ↦ H y t) x) ∧
      (∀ x t, HasTimeDerivAt H x t) ∧
      (∀ x t, complexCurl (fun y ↦ E y t) x + (μ : ℂ) • complexTimeDeriv H x t = -M x t) ∧
      (∀ x t, -complexCurl (fun y ↦ H y t) x + (σ.map Complex.ofReal) *ᵥ E x t = -J x t) :=
  Iff.rfl

/-- Time-domain fictitious wave Maxwell equations:
`∇ × E' + μ ∂_t H' = -M'` and `-∇ × H' + ε ∂_t E' = -J'`. -/
def IsTimeWaveMaxwell (μ : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ)
    (E' H' M' J' : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ) : Prop :=
  (∀ x t, HasAxisDerivsAt (fun y ↦ E' y t) x) ∧
  (∀ x t, HasAxisDerivsAt (fun y ↦ H' y t) x) ∧
  (∀ x t, HasTimeDerivAt E' x t) ∧
  (∀ x t, HasTimeDerivAt H' x t) ∧
  (∀ x t, complexCurl (fun y ↦ E' y t) x + (μ : ℂ) • complexTimeDeriv H' x t = -M' x t) ∧
  (∀ x t, -complexCurl (fun y ↦ H' y t) x +
    (ε.map Complex.ofReal) *ᵥ complexTimeDeriv E' x t = -J' x t)

theorem isTimeWaveMaxwell_iff (μ : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ)
    (E' H' M' J' : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℂ) :
    IsTimeWaveMaxwell μ ε E' H' M' J' ↔
      (∀ x t, HasAxisDerivsAt (fun y ↦ E' y t) x) ∧
      (∀ x t, HasAxisDerivsAt (fun y ↦ H' y t) x) ∧
      (∀ x t, HasTimeDerivAt E' x t) ∧
      (∀ x t, HasTimeDerivAt H' x t) ∧
      (∀ x t, complexCurl (fun y ↦ E' y t) x + (μ : ℂ) • complexTimeDeriv H' x t = -M' x t) ∧
      (∀ x t, -complexCurl (fun y ↦ H' y t) x +
        (ε.map Complex.ofReal) *ᵥ complexTimeDeriv E' x t = -J' x t) :=
  Iff.rfl

/-- Time-harmonic space-time field `F(x, t) = exp (-i ω t) F₀(x)` implementing the Fourier
convention `∂_t ↔ -i ω`. -/
noncomputable def timeHarmonicField (ω : ℂ) (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Fin 3 → ℂ :=
  Complex.exp (-Complex.I * ω * t) • F x

theorem timeHarmonicField_def (ω : ℂ) (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    timeHarmonicField ω F x t = Complex.exp (-Complex.I * ω * t) • F x := rfl

private theorem hasDerivAt_timeHarmonic_phase (ω : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (-Complex.I * ω * (τ : ℂ)))
      ((-Complex.I * ω) * Complex.exp (-Complex.I * ω * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (-Complex.I * ω) * (τ : ℂ)) (-Complex.I * ω) t := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I * ω)
  simpa [mul_comm] using h1.cexp

theorem timeHarmonicField_hasTimeDerivAt (ω : ℂ) (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasTimeDerivAt (timeHarmonicField ω F) x t := fun k ↦ by
  simpa [timeHarmonicField, Pi.smul_apply, smul_eq_mul] using
    ((hasDerivAt_timeHarmonic_phase ω t).mul_const (F x k)).differentiableAt

/-- Under the time-harmonic ansatz `exp (-i ω t) F(x)`, the time derivative satisfies
`∂_t ↔ -i ω`. -/
theorem complexTimeDeriv_timeHarmonicField (ω : ℂ) (F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    complexTimeDeriv (timeHarmonicField ω F) x t =
      (-Complex.I * ω * Complex.exp (-Complex.I * ω * t)) • F x := by
  ext k
  have hd := ((hasDerivAt_timeHarmonic_phase ω t).mul_const (F x k)).deriv
  simpa [complexTimeDeriv, timeHarmonicField, Pi.smul_apply, smul_eq_mul, mul_assoc] using hd

/-- Exact equivalence between the time-domain and frequency-domain diffusive Maxwell equations
(`eq:time` ↔ `eq:freq`) on time-harmonic fields `exp (-i ω t) F(x)`. -/
theorem isTimeDiffusiveMaxwell_timeHarmonic_iff (μ : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ)
    (E H M J : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) :
    IsTimeDiffusiveMaxwell μ σ (timeHarmonicField ω E) (timeHarmonicField ω H)
        (timeHarmonicField ω M) (timeHarmonicField ω J) ↔
      IsFreqDiffusiveMaxwell μ σ ω E H M J := by
  have hexp : ∀ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) ≠ 0 :=
    fun t ↦ Complex.exp_ne_zero _
  constructor
  · rintro ⟨hdE, hdH, _, hFar, hAmp⟩
    refine ⟨fun x ↦ (hasAxisDerivsAt_smul_iff (hexp 0) E x).mp (hdE x 0),
      fun x ↦ (hasAxisDerivsAt_smul_iff (hexp 0) H x).mp (hdH x 0), fun x ↦ ?_, fun x ↦ ?_⟩
    · have hf := hFar x 0
      simp only [timeHarmonicField, complexTimeDeriv_timeHarmonicField, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, one_smul, mul_one, smul_smul] at hf
      simpa [sub_eq_add_neg, neg_smul, mul_comm, mul_left_comm, mul_assoc] using hf
    · have ha := hAmp x 0
      simp only [timeHarmonicField, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_smul] at ha
      exact ha
  · rintro ⟨hdE, hdH, hFar, hAmp⟩
    refine ⟨fun x t ↦ (hasAxisDerivsAt_smul_iff (hexp t) E x).mpr (hdE x),
      fun x t ↦ (hasAxisDerivsAt_smul_iff (hexp t) H x).mpr (hdH x),
      fun x t ↦ timeHarmonicField_hasTimeDerivAt ω H x t, fun x t ↦ ?_, fun x t ↦ ?_⟩
    · set c := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
      have hf := congr_arg (fun v ↦ c • v) (hFar x)
      simp only [timeHarmonicField, complexCurl_smul, complexTimeDeriv_timeHarmonicField,
        smul_sub, smul_neg, smul_smul] at hf ⊢
      have hcoef : (μ : ℂ) * (-Complex.I * (ω : ℂ) * c) =
          -(c * (Complex.I * (ω : ℂ) * (μ : ℂ))) := by ring
      rw [hcoef, neg_smul, ← sub_eq_add_neg]
      exact hf
    · set c := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
      have ha := congr_arg (fun v ↦ c • v) (hAmp x)
      simp only [timeHarmonicField, complexCurl_smul, Matrix.mulVec_smul, smul_add,
        smul_neg] at ha ⊢
      exact ha

/-- Exact equivalence between the time-domain and frequency-domain fictitious wave Maxwell
equations on time-harmonic fields `exp (-i ω' t) F'(x)`. -/
theorem isTimeWaveMaxwell_timeHarmonic_iff (μ : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) (ω' : ℂ)
    (E' H' M' J' : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) :
    IsTimeWaveMaxwell μ ε (timeHarmonicField ω' E') (timeHarmonicField ω' H')
        (timeHarmonicField ω' M') (timeHarmonicField ω' J') ↔
      IsFreqWaveMaxwell μ ε ω' E' H' M' J' := by
  have hexp : ∀ t : ℝ, Complex.exp (-Complex.I * ω' * (t : ℂ)) ≠ 0 :=
    fun t ↦ Complex.exp_ne_zero _
  constructor
  · rintro ⟨hdE, hdH, _, _, hFar, hAmp⟩
    refine ⟨fun x ↦ (hasAxisDerivsAt_smul_iff (hexp 0) E' x).mp (hdE x 0),
      fun x ↦ (hasAxisDerivsAt_smul_iff (hexp 0) H' x).mp (hdH x 0), fun x ↦ ?_, fun x ↦ ?_⟩
    · have hf := hFar x 0
      simp only [timeHarmonicField, complexTimeDeriv_timeHarmonicField, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, one_smul, mul_one, smul_smul] at hf
      simpa [sub_eq_add_neg, neg_smul, mul_comm, mul_left_comm, mul_assoc] using hf
    · have ha := hAmp x 0
      simp only [timeHarmonicField, complexTimeDeriv_timeHarmonicField, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, one_smul, mul_one] at ha
      rw [Matrix.mulVec_smul] at ha
      simpa [sub_eq_add_neg, neg_mul, neg_smul] using ha
  · rintro ⟨hdE, hdH, hFar, hAmp⟩
    refine ⟨fun x t ↦ (hasAxisDerivsAt_smul_iff (hexp t) E' x).mpr (hdE x),
      fun x t ↦ (hasAxisDerivsAt_smul_iff (hexp t) H' x).mpr (hdH x),
      fun x t ↦ timeHarmonicField_hasTimeDerivAt ω' E' x t,
      fun x t ↦ timeHarmonicField_hasTimeDerivAt ω' H' x t, fun x t ↦ ?_, fun x t ↦ ?_⟩
    · set c := Complex.exp (-Complex.I * ω' * (t : ℂ))
      have hf := congr_arg (fun v ↦ c • v) (hFar x)
      simp only [timeHarmonicField, complexCurl_smul, complexTimeDeriv_timeHarmonicField,
        smul_sub, smul_neg, smul_smul] at hf ⊢
      have hcoef : (μ : ℂ) * (-Complex.I * ω' * c) = -(c * (Complex.I * ω' * (μ : ℂ))) := by ring
      rw [hcoef, neg_smul, ← sub_eq_add_neg]
      exact hf
    · set c := Complex.exp (-Complex.I * ω' * (t : ℂ))
      have ha := congr_arg (fun v ↦ c • v) (hAmp x)
      simp only [timeHarmonicField, complexCurl_smul, complexTimeDeriv_timeHarmonicField,
        Matrix.mulVec_smul, smul_sub, smul_neg, smul_smul] at ha ⊢
      have hcoef : -Complex.I * ω' * c = -(c * (Complex.I * ω')) := by ring
      rw [hcoef, neg_smul, ← sub_eq_add_neg]
      exact ha

/-! ### Green's Function Recovery -/

/-- Electrical Green's function recovery: for `ω > 0`, `ω₀ > 0`, and nonzero source current
component `J_j`, the diffusive ratio `E_k / J_j` equals `γ * (E_k / (γ * J_j))` where
`γ = correspondenceFactor ω ω₀`. -/
theorem greenEJ_eq_wave {ω ω₀ : ℝ} {E_k J_j : ℂ} (hω : 0 < ω) (hω₀ : 0 < ω₀) (hJ : J_j ≠ 0) :
    E_k / J_j =
      correspondenceFactor ω ω₀ * (E_k / (correspondenceFactor ω ω₀ * J_j)) := by
  have hγ : correspondenceFactor ω ω₀ ≠ 0 := correspondenceFactor_ne_zero hω hω₀
  field_simp

/-- Magnetic Green's function recovery: for `ω > 0`, `ω₀ > 0`, and nonzero source current
component `J_j`, the diffusive ratio `H_k / J_j` equals `(γ * H_k) / (γ * J_j)` where
`γ = correspondenceFactor ω ω₀`. -/
theorem greenHJ_eq_wave {ω ω₀ : ℝ} {H_k J_j : ℂ} (hω : 0 < ω) (hω₀ : 0 < ω₀) (hJ : J_j ≠ 0) :
    H_k / J_j =
      (correspondenceFactor ω ω₀ * H_k) / (correspondenceFactor ω ω₀ * J_j) := by
  have hγ : correspondenceFactor ω ω₀ ≠ 0 := correspondenceFactor_ne_zero hω hω₀
  field_simp

/-! ### Time-to-Frequency Fictitious Wave Transform and Tail Convergence -/

/-- Finite-horizon time-to-frequency fictitious wave transform
`∫₀^{Tmax} F(t) exp (i ω' t) dt` with `ω' = fictitiousFreq ω ω₀`. -/
noncomputable def fictitiousWaveTransform (ω ω₀ Tmax : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..Tmax, F t * Complex.exp (Complex.I * fictitiousFreq ω ω₀ * t)

theorem fictitiousWaveTransform_def (ω ω₀ Tmax : ℝ) (F : ℝ → ℂ) :
    fictitiousWaveTransform ω ω₀ Tmax F =
      ∫ t in (0 : ℝ)..Tmax, F t * Complex.exp (Complex.I * fictitiousFreq ω ω₀ * t) := rfl

@[simp, grind =]
theorem fictitiousWaveTransform_zero (ω ω₀ : ℝ) (F : ℝ → ℂ) :
    fictitiousWaveTransform ω ω₀ 0 F = 0 := by
  simp [fictitiousWaveTransform]

/-- Exponential tail convergence bound for the fictitious wave transform: if `F` is continuous
on `[0, T₂]` and bounded by `B` on `[T₁, T₂]` (`0 ≤ T₁ ≤ T₂`), then for `ω > 0` and `ω₀ > 0`,
the truncation difference over `[T₁, T₂]` satisfies
`‖W(T₂) - W(T₁)‖ ≤ (B / √(ω ω₀)) (exp (-√(ω ω₀) T₁) - exp (-√(ω ω₀) T₂))`. -/
theorem norm_fictitiousWaveTransform_sub_le {ω ω₀ T₁ T₂ B : ℝ} {F : ℝ → ℂ}
    (hω : 0 < ω) (hω₀ : 0 < ω₀) (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂)
    (hF : ContinuousOn F (Set.Icc 0 T₂)) (hbound : ∀ t ∈ Set.Icc T₁ T₂, ‖F t‖ ≤ B) :
    ‖fictitiousWaveTransform ω ω₀ T₂ F - fictitiousWaveTransform ω ω₀ T₁ F‖ ≤
      B / Real.sqrt (ω * ω₀) *
        (Real.exp (-Real.sqrt (ω * ω₀) * T₁) - Real.exp (-Real.sqrt (ω * ω₀) * T₂)) := by
  set α : ℝ := Real.sqrt (ω * ω₀)
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos hω hω₀)
  set g : ℝ → ℂ := fun t ↦ F t * Complex.exp (Complex.I * fictitiousFreq ω ω₀ * t)
  have hkerCont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * fictitiousFreq ω ω₀ * t)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hgCont : ContinuousOn g (Set.Icc 0 T₂) := hF.mul hkerCont.continuousOn
  have hgInt01 : IntervalIntegrable g volume 0 T₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT₁]
    exact hgCont.mono (Set.Icc_subset_Icc_right hT₁₂)
  have hgInt12 : IntervalIntegrable g volume T₁ T₂ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT₁₂]
    exact hgCont.mono (Set.Icc_subset_Icc_left hT₁)
  have hdiff :
      fictitiousWaveTransform ω ω₀ T₂ F - fictitiousWaveTransform ω ω₀ T₁ F =
        ∫ t in T₁..T₂, g t := by
    rw [fictitiousWaveTransform_def, fictitiousWaveTransform_def,
      ← integral_add_adjacent_intervals hgInt01 hgInt12]
    ring
  rw [hdiff]
  have hboundInt : IntervalIntegrable (fun t : ℝ ↦ B * Real.exp (-α * t)) volume T₁ T₂ := by
    have hcont : Continuous (fun t : ℝ ↦ B * Real.exp (-α * t)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact hcont.intervalIntegrable T₁ T₂
  have hpt : ∀ t ∈ Set.Ioc T₁ T₂, ‖g t‖ ≤ B * Real.exp (-α * t) := by
    intro t ht
    have htIcc : t ∈ Set.Icc T₁ T₂ := ⟨ht.1.le, ht.2⟩
    calc
      ‖g t‖ = ‖F t‖ * ‖Complex.exp (Complex.I * fictitiousFreq ω ω₀ * t)‖ := norm_mul _ _
      _ = ‖F t‖ * Real.exp (-α * t) := by rw [norm_exp_I_mul_fictitiousFreq_mul_t]
      _ ≤ B * Real.exp (-α * t) :=
        mul_le_mul_of_nonneg_right (hbound t htIcc) (Real.exp_nonneg _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le hT₁₂
    (Filter.Eventually.of_forall hpt) hboundInt
  have heval :
      (∫ t in T₁..T₂, B * Real.exp (-α * t)) =
        B / α * (Real.exp (-α * T₁) - Real.exp (-α * T₂)) := by
    have hderiv :
        ∀ t ∈ Set.uIcc T₁ T₂,
          HasDerivAt (fun s : ℝ ↦ -(B / α) * Real.exp (-α * s)) (B * Real.exp (-α * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t :=
        h1.exp
      have h3 := h2.const_mul (-(B / α))
      convert h3 using 1
      field_simp
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hboundInt
    rw [hftc]
    ring
  rw [heval] at hle
  exact hle

/-- Steady-state convergence of the fictitious wave transform: for any continuous bounded field
`F` on `[0, ∞)` and positive frequencies `ω, ω₀ > 0`, `fictitiousWaveTransform ω ω₀ T F`
converges to a finite steady-state limit as `T → ∞`. -/
theorem exists_tendsto_fictitiousWaveTransform {ω ω₀ B : ℝ} {F : ℝ → ℂ}
    (hω : 0 < ω) (hω₀ : 0 < ω₀) (hF : ContinuousOn F (Set.Ici 0))
    (hbound : ∀ t ≥ 0, ‖F t‖ ≤ B) :
    ∃ W : ℂ, Filter.Tendsto (fun T ↦ fictitiousWaveTransform ω ω₀ T F)
      Filter.atTop (nhds W) := by
  set α : ℝ := Real.sqrt (ω * ω₀)
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos hω hω₀)
  have hB : 0 ≤ B := le_trans (norm_nonneg (F 0)) (hbound 0 le_rfl)
  have hdist : ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → 0 ≤ T₂ →
      dist (fictitiousWaveTransform ω ω₀ T₁ F) (fictitiousWaveTransform ω ω₀ T₂ F) ≤
        B / α * Real.exp (-α * min T₁ T₂) := by
    intro T₁ T₂ hT₁ hT₂
    have hpair : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        ‖fictitiousWaveTransform ω ω₀ b F - fictitiousWaveTransform ω ω₀ a F‖ ≤
          B / α * Real.exp (-α * a) := fun a b ha hab ↦ by
      have h1 := norm_fictitiousWaveTransform_sub_le hω hω₀ ha hab
        (hF.mono fun _ ht ↦ ht.1) (fun t ht ↦ hbound t (le_trans ha ht.1))
      have h2 : Real.exp (-α * a) - Real.exp (-α * b) ≤ Real.exp (-α * a) := by
        linarith [Real.exp_pos (-α * b)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg hB hα.le))
    rcases le_total T₁ T₂ with hle | hle
    · rw [min_eq_left hle, dist_comm, dist_eq_norm]
      exact hpair T₁ T₂ hT₁ hle
    · rw [min_eq_right hle, dist_eq_norm]
      exact hpair T₂ T₁ hT₂ hle
  have hcauchy : Cauchy (Filter.map (fun T ↦ fictitiousWaveTransform ω ω₀ T F) Filter.atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ B / α * Real.exp (-α * T₀) < ε := by
      have hlim : Filter.Tendsto (fun T : ℝ ↦ B / α * Real.exp (-α * T)) Filter.atTop (nhds 0) := by
        have hexp : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-α * T)) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp
            (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
        simpa using hexp.const_mul (B / α)
      have hev := (hlim.eventually (Iio_mem_nhds hε)).and (Filter.eventually_ge_atTop (0 : ℝ))
      obtain ⟨T₀, hlt, hge⟩ := hev.exists
      exact ⟨T₀, hge, hlt⟩
    refine ⟨(fun T ↦ fictitiousWaveTransform ω ω₀ T F) '' Set.Ici T₀,
      Filter.image_mem_map (Filter.Ici_mem_atTop T₀), ?_⟩
    rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
    have hmin : T₀ ≤ min T₁ T₂ := le_min hT₁ hT₂
    have hexp_le : Real.exp (-α * min T₁ T₂) ≤ Real.exp (-α * T₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact lt_of_le_of_lt
      ((hdist T₁ T₂ (le_trans hT₀.1 hT₁) (le_trans hT₀.1 hT₂)).trans
        (mul_le_mul_of_nonneg_left hexp_le (div_nonneg hB hα.le))) hT₀.2
  exact CompleteSpace.complete hcauchy

/-! ### Explicit Nonzero Plane-Wave Solution (Joint Non-Vacuity Witness) -/

/-- Explicit smooth electric field `E(x) = exp (i (1 + i) x₂) e₀` of a plane wave propagating
in the `z`-direction inside a uniform conductive medium with `μ = 1`, `σ = 2 I₃`, `ω = 1`. -/
noncomputable def planeWaveE (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![Complex.exp (Complex.I * (1 + Complex.I) * x 2), 0, 0]

theorem planeWaveE_def (x : EuclideanSpace ℝ (Fin 3)) :
    planeWaveE x = ![Complex.exp (Complex.I * (1 + Complex.I) * x 2), 0, 0] := rfl

/-- Explicit smooth magnetic field `H(x) = (1 + i) exp (i (1 + i) x₂) e₁` paired with
`planeWaveE` in a uniform conductive medium with `μ = 1`, `σ = 2 I₃`, `ω = 1`. -/
noncomputable def planeWaveH (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![0, (1 + Complex.I) * Complex.exp (Complex.I * (1 + Complex.I) * x 2), 0]

theorem planeWaveH_def (x : EuclideanSpace ℝ (Fin 3)) :
    planeWaveH x = ![0, (1 + Complex.I) * Complex.exp (Complex.I * (1 + Complex.I) * x 2), 0] :=
  rfl

private theorem hasDerivAt_planeWavePhase (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt
      (fun s : ℝ ↦
        Complex.exp (Complex.I * (1 + Complex.I) *
          (((x + s • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)) 2 : ℂ)))
      ((if j = 2 then Complex.I * (1 + Complex.I) else 0) *
        Complex.exp (Complex.I * (1 + Complex.I) * (x 2 : ℂ))) 0 := by
  have hcoord : ∀ s : ℝ,
      ((x + s • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)) 2 =
        x 2 + s * (if j = 2 then (1 : ℝ) else 0) := by
    intro s
    by_cases hj : j = 2
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  have hfn :
      (fun s : ℝ ↦
        Complex.exp (Complex.I * (1 + Complex.I) *
          (((x + s • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)) 2 : ℂ))) =
      (fun s : ℝ ↦
        Complex.exp (Complex.I * (1 + Complex.I) *
          ((x 2 : ℂ) + (s : ℂ) * (if j = 2 then (1 : ℂ) else 0)))) := by
    ext s
    rw [hcoord s]
    by_cases hj : j = 2 <;> simp [hj]
  rw [hfn]
  set c : ℂ := Complex.I * (1 + Complex.I)
  have hlin :
      HasDerivAt
        (fun s : ℝ ↦ c * ((x 2 : ℂ) + (s : ℂ) * (if j = 2 then (1 : ℂ) else 0)))
        (if j = 2 then c else 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) 0 :=
      Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.mul_const (if j = 2 then (1 : ℂ) else 0)).const_add (x 2 : ℂ)
    have h3 := h2.const_mul c
    convert h3 using 1
    by_cases hj : j = 2 <;> simp [hj]
  have hexp := hlin.cexp
  convert hexp using 1
  simp [mul_comm]

/-- `planeWaveE` has coordinate axis derivatives at every point `x`. -/
theorem planeWaveE_hasAxisDerivsAt (x : EuclideanSpace ℝ (Fin 3)) :
    HasAxisDerivsAt planeWaveE x := fun j k ↦ by
  fin_cases k
  · simpa [planeWaveE] using (hasDerivAt_planeWavePhase j x).differentiableAt
  · simp [planeWaveE]
  · simp [planeWaveE]

/-- `planeWaveH` has coordinate axis derivatives at every point `x`. -/
theorem planeWaveH_hasAxisDerivsAt (x : EuclideanSpace ℝ (Fin 3)) :
    HasAxisDerivsAt planeWaveH x := fun j k ↦ by
  fin_cases k
  · simp [planeWaveH]
  · simpa [planeWaveH] using
      ((hasDerivAt_planeWavePhase j x).const_mul (1 + Complex.I)).differentiableAt
  · simp [planeWaveH]

private theorem complexCurl_planeWaveE (x : EuclideanSpace ℝ (Fin 3)) :
    complexCurl planeWaveE x =
      ![0, Complex.I * (1 + Complex.I) * Complex.exp (Complex.I * (1 + Complex.I) * x 2), 0] := by
  have hd : ∀ j : Fin 3,
      complexPartialDeriv j planeWaveE x 0 =
        (if j = 2 then Complex.I * (1 + Complex.I) else 0) *
          Complex.exp (Complex.I * (1 + Complex.I) * x 2) := fun j ↦ by
    rw [complexPartialDeriv_def]
    simpa [planeWaveE] using (hasDerivAt_planeWavePhase j x).deriv
  have hd1 : ∀ j : Fin 3, complexPartialDeriv j planeWaveE x 1 = 0 := fun j ↦ by
    rw [complexPartialDeriv_def]
    simp [planeWaveE]
  have hd2 : ∀ j : Fin 3, complexPartialDeriv j planeWaveE x 2 = 0 := fun j ↦ by
    rw [complexPartialDeriv_def]
    simp [planeWaveE]
  rw [complexCurl_def]
  ext i
  fin_cases i <;> simp [hd, hd1, hd2]

private theorem complexCurl_planeWaveH (x : EuclideanSpace ℝ (Fin 3)) :
    complexCurl planeWaveH x =
      ![-(Complex.I * (1 + Complex.I) ^ 2 * Complex.exp (Complex.I * (1 + Complex.I) * x 2)),
        0, 0] := by
  have hd0 : ∀ j : Fin 3, complexPartialDeriv j planeWaveH x 0 = 0 := fun j ↦ by
    rw [complexPartialDeriv_def]
    simp [planeWaveH]
  have hd1 : ∀ j : Fin 3,
      complexPartialDeriv j planeWaveH x 1 =
        (1 + Complex.I) * ((if j = 2 then Complex.I * (1 + Complex.I) else 0) *
          Complex.exp (Complex.I * (1 + Complex.I) * x 2)) := fun j ↦ by
    rw [complexPartialDeriv_def]
    simpa [planeWaveH] using
      ((hasDerivAt_planeWavePhase j x).const_mul (1 + Complex.I)).deriv
  have hd2 : ∀ j : Fin 3, complexPartialDeriv j planeWaveH x 2 = 0 := fun j ↦ by
    rw [complexPartialDeriv_def]
    simp [planeWaveH]
  rw [complexCurl_def]
  ext i
  fin_cases i
  · simp [hd0, hd1, hd2]
    ring
  · simp [hd0, hd1, hd2]
  · simp [hd0, hd1, hd2]

/-- The explicit plane wave `(planeWaveE, planeWaveH)` is a nonzero source-free solution of the
frequency-domain diffusive Maxwell system for `μ = 1`, `σ = isotropicConductivity 2`, `ω = 1`. -/
theorem planeWave_isFreqDiffusiveMaxwell :
    IsFreqDiffusiveMaxwell 1 (isotropicConductivity 2) 1 planeWaveE planeWaveH 0 0 := by
  refine ⟨planeWaveE_hasAxisDerivsAt, planeWaveH_hasAxisDerivsAt, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [complexCurl_planeWaveE]
    ext i
    fin_cases i
    · simp [planeWaveH]
    · simp [planeWaveH, smul_eq_mul]
      ring
    · simp [planeWaveH]
  · rw [complexCurl_planeWaveH]
    ext i
    fin_cases i
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.map_apply, isotropicConductivity_apply, planeWaveE,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, add_zero]
      have hsq : Complex.I * (1 + Complex.I) ^ 2 = (-2 : ℂ) := by
        apply Complex.ext
        · simp [sq]
          norm_num
        · simp [sq]
      rw [hsq]
      norm_num
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, planeWaveE]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, planeWaveE]

/-- Via `isFreqDiffusiveMaxwell_iff_isFreqWaveMaxwell`, the scaled plane wave
`(planeWaveE, γ • planeWaveH)` solves the fictitious wave Maxwell system for `μ = 1`,
`ε = isotropicConductivity 1`, `ω' = fictitiousFreq 1 1`. -/
theorem planeWave_isFreqWaveMaxwell :
    IsFreqWaveMaxwell 1 (isotropicConductivity 1) (fictitiousFreq 1 1)
      planeWaveE (fun x ↦ correspondenceFactor 1 1 • planeWaveH x) 0 0 := by
  have hσε : isotropicConductivity 2 = (2 * (1 : ℝ)) • isotropicConductivity 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hwave :=
    (isFreqDiffusiveMaxwell_iff_isFreqWaveMaxwell (μ := 1) (ω := 1) (ω₀ := 1)
      (σ := isotropicConductivity 2) (ε := isotropicConductivity 1)
      (E := planeWaveE) (H := planeWaveH) (M := 0) (J := 0)
      one_pos one_pos hσε).mp planeWave_isFreqDiffusiveMaxwell
  have hJ : (fun x : EuclideanSpace ℝ (Fin 3) ↦
      correspondenceFactor 1 1 • (0 : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) x) = 0 := by
    ext x i
    simp
  rwa [hJ] at hwave

/-- The explicit plane wave has nonzero electric and magnetic fields at the origin, witnessing
joint non-vacuity of `IsFreqDiffusiveMaxwell` and `IsFreqWaveMaxwell`. -/
theorem planeWave_ne_zero :
    planeWaveE 0 ≠ 0 ∧ planeWaveH 0 ≠ 0 ∧
      correspondenceFactor 1 1 • planeWaveH 0 ≠ 0 := by
  have h1I : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hE : planeWaveE 0 ≠ 0 := fun h ↦ by
    have := congr_fun h 0
    simp [planeWaveE] at this
  have hH : planeWaveH 0 ≠ 0 := fun h ↦ h1I (by simpa [planeWaveH] using congr_fun h 1)
  refine ⟨hE, hH, fun h ↦
    hH ((smul_eq_zero.mp h).resolve_left (correspondenceFactor_ne_zero one_pos one_pos))⟩

end Papers.arxiv_2212_00356

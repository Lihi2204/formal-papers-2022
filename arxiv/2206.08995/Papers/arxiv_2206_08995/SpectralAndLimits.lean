module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frame, Aaron Towne, "Space-time POD
   and the Hankel matrix", arXiv:2206.08995 (arXiv:2206.08995v1),
   https://arxiv.org/abs/2206.08995. Original paper copyright (c) 2022 Peter Frame, Aaron Towne,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.Convolution
public import Papers.arxiv_2206_08995.ContinuousPOD

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spectral POD and Continuous Time-Window Limits of Space-Time POD

Continuous and discrete spectral POD (SPOD), finite-window Bartlett and `L → ∞` Wiener–Khinchin
theorems, long-time equivalence of stationary space-time POD with SPOD, short-time reduction on
`[0, T]` to space-only POD, and `ι = Fin 2` non-vacuity, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_08995.angularFourier_eq_fourier`, `IsWideSenseStationary`,
  `conjTranspose_crossSpectralDensity`: Fourier bridge, stationarity, and CSD Hermitian symmetry.
* `Papers.arxiv_2206_08995.windowedFourier`, `correlationKernel_windowedFourier_eq_bartlett`,
  `tendsto_bartlett_crossSpectralDensity`, `dftBlockMatrix`: Bartlett and Wiener–Khinchin limits.
* `Papers.arxiv_2206_08995.stationary_stpod_eq_convolution`,
  `angularFourier_stationary_stpod_eigenmode`, `harmonicSpaceTimeMode`,
  `harmonicSpaceTimeMode_eigenmode_iff_spod`, `modeSpectralEnergy`: long-time limit to SPOD.
* `Papers.arxiv_2206_08995.shortTime_const_mode_eigenmode`, `shortTime_eigenmode_time_const`,
  `shortTime_zero_avg_kernel`, `shortTime_tendsto_contPODEnergy`,
  `joint_spectral_and_limits_nonvacuity`: short-time limit to space-only POD and joint witness.

## Source correspondence

Formalizes Peter Frame and Aaron Towne, "Space-time POD and the Hankel matrix"
(`arXiv:2206.08995v1`), Sections 4.1–4.2 (Eqs. 4.1–4.11), 5.2 (Eqs. 5.8–5.11), 5.3
(Eqs. 5.12–5.13), and 8.4 (Eq. 8.1).
-/

public section
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder FourierTransform RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2206_08995

section AngularFourierAndStationarity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The angular-frequency temporal Fourier transform at `ω` coincides with `𝓕 f (ω / (2 * π))`. -/
theorem angularFourier_eq_fourier (f : ℝ → E) (ω : ℝ) :
    angularFourier f ω = 𝓕 f (ω / (2 * Real.pi)) := by
  rw [angularFourier_def, Real.fourier_real_eq_integral_exp_smul]; congr 1 with t; congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  push_cast; field_simp [hpi]
@[simp] theorem angularFourier_zero (ω : ℝ) : angularFourier (0 : ℝ → E) ω = 0 := by
  simp [angularFourier_def]
/-- Multiplying by `exp(-i ω t)` preserves `L¹(ℝ)` integrability. -/
theorem integrable_exp_neg_I_mul_smul_iff (f : ℝ → E) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • f t) ↔
      Integrable f := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [show (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • f t) =
      fun t : ℝ ↦ 𝐞 (-⟪t, ω / (2 * Real.pi)⟫) • f t by
    ext t; rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; field_simp [hpi]]; exact Real.fourierIntegral_convergent_iff _
private theorem integrable_bdd_exp_mul {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℂ}
    (hg : Integrable g ν) {θ : α → ℝ} (hθ : Measurable θ) (ω : ℝ) :
    Integrable (fun a ↦ Complex.exp (-Complex.I * (ω : ℂ) * (θ a : ℂ)) * g a) ν := by
  have hm : Measurable (fun a ↦ Complex.exp (-Complex.I * (ω : ℂ) * (θ a : ℂ))) := by fun_prop
  refine hg.bdd_mul (c := 1) hm.aestronglyMeasurable (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Complex.norm_exp, show (-Complex.I * (ω : ℂ) * (θ a : ℂ)).re = 0 by simp, Real.exp_zero]
/-- Scalar-multiplication linearity of the angular-frequency Fourier transform. -/
theorem angularFourier_smul (c : ℂ) (f : ℝ → E) (ω : ℝ) :
    angularFourier (c • f) ω = c • angularFourier f ω := by
  rw [angularFourier_def, angularFourier_def, ← integral_smul]
  exact congr_arg _ (funext fun t ↦ smul_comm _ c (f t))
/-- Additive linearity of the angular-frequency Fourier transform on integrable functions. -/
theorem angularFourier_add {f g : ℝ → E} (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    angularFourier (f + g) ω = angularFourier f ω + angularFourier g ω := by
  rw [angularFourier_def, angularFourier_def, angularFourier_def, ← integral_add
    ((integrable_exp_neg_I_mul_smul_iff f ω).mpr hf)
    ((integrable_exp_neg_I_mul_smul_iff g ω).mpr hg)]
  exact congr_arg _ (funext fun t ↦ smul_add _ (f t) (g t))
private theorem angularFourier_clm_comp [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F) {f : ℝ → E} (hf : Integrable f) (ω : ℝ) :
    angularFourier (fun t ↦ L (f t)) ω = L (angularFourier f ω) := by
  simpa [angularFourier_def] using
    L.integral_comp_comm ((integrable_exp_neg_I_mul_smul_iff f ω).mpr hf)
/-- Wide-sense stationarity of a complex spatiotemporal flow `q`. -/
def IsWideSenseStationary {ι P_space X : Type*} [MeasurableSpace P_space] (P : Measure P_space)
    (q : P_space → X → ℝ → ι → ℂ) (C_stat : X → X → ℝ → Matrix ι ι ℂ) : Prop :=
  ∀ x₁ x₂ t τ, correlationKernel P (fun s y ↦ q s y.1 y.2) (x₁, t + τ) (x₂, t) = C_stat x₁ x₂ τ
theorem isWideSenseStationary_def {ι P_space X : Type*} [MeasurableSpace P_space]
    (P : Measure P_space) (q : P_space → X → ℝ → ι → ℂ) (C_stat : X → X → ℝ → Matrix ι ι ℂ) :
    IsWideSenseStationary P q C_stat = ∀ x₁ x₂ t τ,
      correlationKernel P (fun s y ↦ q s y.1 y.2) (x₁, t + τ) (x₂, t) = C_stat x₁ x₂ τ := by rfl
@[simp] theorem isWideSenseStationary_iff {ι P_space X : Type*} [MeasurableSpace P_space]
    (P : Measure P_space) (q : P_space → X → ℝ → ι → ℂ) (C_stat : X → X → ℝ → Matrix ι ι ℂ) :
    IsWideSenseStationary P q C_stat ↔ ∀ x₁ x₂ t τ,
      correlationKernel P (fun s y ↦ q s y.1 y.2) (x₁, t + τ) (x₂, t) = C_stat x₁ x₂ τ := by rfl
/-- Under wide-sense stationarity, the correlation at `(t₁, t₂)` is `C_stat x₁ x₂ (t₁ - t₂)`. -/
theorem IsWideSenseStationary.correlationKernel_sub {ι P₀ X : Type*} [MeasurableSpace P₀]
    {P : Measure P₀} {q : P₀ → X → ℝ → ι → ℂ} {C_stat : X → X → ℝ → Matrix ι ι ℂ}
    (hstat : IsWideSenseStationary P q C_stat) (x₁ x₂ : X) (t₁ t₂ : ℝ) :
    correlationKernel P (fun s y ↦ q s y.1 y.2) (x₁, t₁) (x₂, t₂) = C_stat x₁ x₂ (t₁ - t₂) := by
  conv_lhs => rw [show t₁ = t₂ + (t₁ - t₂) by ring]
  exact hstat x₁ x₂ t₂ (t₁ - t₂)
/-- Lag-conjugate symmetry `C(x₁, x₂, τ)* = C(x₂, x₁, -τ)` of a wide-sense stationary kernel. -/
theorem IsWideSenseStationary.conjTranspose_eq {ι P_space X : Type*} [MeasurableSpace P_space]
    {P : Measure P_space} {q : P_space → X → ℝ → ι → ℂ} {C_stat : X → X → ℝ → Matrix ι ι ℂ}
    (hstat : IsWideSenseStationary P q C_stat) (x₁ x₂ : X) (τ : ℝ) :
    (C_stat x₁ x₂ τ)ᴴ = C_stat x₂ x₁ (-τ) := by
  rw [← hstat x₁ x₂ 0 τ, conjTranspose_correlationKernel, hstat.correlationKernel_sub]; simp
/-- Hermitian swap symmetry `S_ω(x₁, x₂)* = S_ω(x₂, x₁)` of `crossSpectralDensity`. -/
theorem conjTranspose_crossSpectralDensity {ι X : Type*} {C_stat : X → X → ℝ → Matrix ι ι ℂ}
    {x₁ x₂ : X} (hsymm : ∀ τ, (C_stat x₁ x₂ τ)ᴴ = C_stat x₂ x₁ (-τ)) (ω : ℝ) :
    (crossSpectralDensity C_stat ω x₁ x₂)ᴴ = crossSpectralDensity C_stat ω x₂ x₁ := by
  ext i₁ i₂; simp only [Matrix.conjTranspose_apply, crossSpectralDensity_apply,
    angularFourier_def, smul_eq_mul, Complex.star_def, ← integral_conj]
  rw [show (fun τ : ℝ ↦ conj (Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) *
        C_stat x₁ x₂ τ i₂ i₁)) = fun τ : ℝ ↦
      Complex.exp (-Complex.I * (ω : ℂ) * ((-τ : ℝ) : ℂ)) * C_stat x₂ x₁ (-τ) i₁ i₂ by
    ext τ; have hentry : conj (C_stat x₁ x₂ τ i₂ i₁) = C_stat x₂ x₁ (-τ) i₁ i₂ := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hsymm τ) i₁) i₂
    rw [map_mul, hentry, ← Complex.exp_conj]; congr 2; simp [Complex.conj_ofReal]]
  exact MeasureTheory.integral_neg_eq_self
    (fun u : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)) * C_stat x₂ x₁ u i₁ i₂) volume
end AngularFourierAndStationarity

section WienerKhinchinAndDFT
variable {ι P_space X : Type*}

/-- Normalized length-`L` finite-segment temporal Fourier transform of a flow realization. -/
def windowedFourier (L : ℝ) (q : P_space → X → ℝ → ι → ℂ) (ω : ℝ) (s : P_space) (x : X) : ι → ℂ :=
  fun i ↦ ((Real.sqrt L : ℂ)⁻¹) *
    ∫ t in Set.Icc 0 L, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * q s x t i
theorem windowedFourier_def (L : ℝ) (q : P_space → X → ℝ → ι → ℂ) (ω : ℝ) (s : P_space) (x : X) :
    windowedFourier L q ω s x = fun i ↦ ((Real.sqrt L : ℂ)⁻¹) *
      ∫ t in Set.Icc 0 L, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * q s x t i := by rfl
@[simp] theorem windowedFourier_apply (L : ℝ) (q : P_space → X → ℝ → ι → ℂ)
    (ω : ℝ) (s : P_space) (x : X) (i : ι) : windowedFourier L q ω s x i = ((Real.sqrt L : ℂ)⁻¹) *
      ∫ t in Set.Icc 0 L, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * q s x t i := by rfl
private theorem setIntegral_square_sub_eq_bartlett {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Icc (-L) L) volume) :
    (∫ t₁ in Set.Icc 0 L, ∫ t₂ in Set.Icc 0 L, g (t₁ - t₂)) =
      ∫ τ in Set.Icc (-L) L, ((L - |τ| : ℝ) : ℂ) * g τ := by
  have hinner : ∀ t₁ ∈ Set.Icc 0 L, (∫ t₂ in Set.Icc 0 L, g (t₁ - t₂)) =
      ∫ τ in Set.Icc (-L) L, (Set.Icc (t₁ - L) t₁).indicator g τ := fun t₁ ht₁ ↦ by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_sub_left_eq_self _ volume t₁, show (fun τ : ℝ ↦
        (Set.Icc 0 L).indicator (fun t₂ ↦ g (t₁ - t₂)) (t₁ - τ)) =
        (Set.Icc (t₁ - L) t₁).indicator g from funext fun τ ↦ by
      by_cases hτ : τ ∈ Set.Icc (t₁ - L) t₁
      · rw [Set.indicator_of_mem (show t₁ - τ ∈ Set.Icc 0 L from
          ⟨by linarith [hτ.2], by linarith [hτ.1]⟩), Set.indicator_of_mem hτ, sub_sub_cancel]
      · rw [Set.indicator_of_notMem fun h ↦ hτ ⟨by linarith [h.2], by linarith [h.1]⟩,
          Set.indicator_of_notMem hτ]]
    have hinter : Set.Icc (-L) L ∩ Set.Icc (t₁ - L) t₁ = Set.Icc (t₁ - L) t₁ :=
      Set.inter_eq_right.mpr fun τ hτ ↦ ⟨by linarith [ht₁.1, hτ.1], by linarith [ht₁.2, hτ.2]⟩
    rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, hinter,
      MeasureTheory.integral_indicator measurableSet_Icc]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hinner]
  let ν₁ : Measure ℝ := volume.restrict (Set.Icc 0 L); let ν₂ := volume.restrict (Set.Icc (-L) L)
  have _ : IsFiniteMeasure ν₁ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - L ≤ p.2 ∧ p.2 ≤ p.1}
  have hH : Integrable (S.indicator fun p : ℝ × ℝ ↦ g p.2) (ν₁.prod ν₂) :=
    (hg.integrable.comp_snd ν₁).indicator ((measurableSet_le (measurable_fst.sub_const L)
      measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))
  change (∫ t₁, ∫ τ, S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t₁, τ) ∂ν₂ ∂ν₁) = _
  rw [← MeasureTheory.integral_prod _ hH, MeasureTheory.integral_prod_symm _ hH]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
  have hind2 : (fun t₁ : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t₁, τ)) =
      (Set.Icc τ (τ + L)).indicator fun _ ↦ g τ := funext fun t₁ ↦ by
    by_cases ht₁ : t₁ ∈ Set.Icc τ (τ + L)
    · rw [Set.indicator_of_mem (show (t₁, τ) ∈ S from ⟨by linarith [ht₁.2], ht₁.1⟩),
        Set.indicator_of_mem ht₁]
    · rw [Set.indicator_of_notMem (fun h : (t₁, τ) ∈ S ↦ ht₁ ⟨h.2, by linarith [h.1]⟩),
        Set.indicator_of_notMem ht₁]
  have hle : (0 : ℝ) ⊔ τ ≤ L ⊓ (τ + L) :=
    sup_le_iff.mpr ⟨le_inf hL.le (by linarith [hτ.1]), le_inf hτ.2 (by linarith [hL.le])⟩
  rw [hind2, MeasureTheory.setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc,
    MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hle, Complex.real_smul]
  congr 1; norm_cast; rcases le_total 0 τ with h0 | h0
  · rw [abs_of_nonneg h0, max_eq_right h0, min_eq_left (by linarith)]
  · rw [abs_of_nonpos h0, max_eq_left h0, min_eq_right (by linarith)]; ring
/-- Finite-window Bartlett identity for wide-sense stationary flows on `[0, L]`. -/
theorem correlationKernel_windowedFourier_eq_bartlett [MeasurableSpace P_space]
    {P : Measure P_space} [SFinite P] {q : P_space → X → ℝ → ι → ℂ}
    {C_stat : X → X → ℝ → Matrix ι ι ℂ} (hstat : IsWideSenseStationary P q C_stat) {L : ℝ}
    (hL : 0 < L) (ω : ℝ) (x₁ x₂ : X) (i₁ i₂ : ι) (hq_int : Integrable (fun p : P_space × (ℝ × ℝ) ↦
        q p.1 x₁ p.2.1 i₁ * star (q p.1 x₂ p.2.2 i₂))
      (P.prod ((volume.restrict (Set.Icc 0 L)).prod (volume.restrict (Set.Icc 0 L)))))
    (hC_int : IntegrableOn (fun τ ↦ C_stat x₁ x₂ τ i₁ i₂) (Set.Icc (-L) L) volume) :
    correlationKernel P (windowedFourier L q ω) x₁ x₂ i₁ i₂ = ∫ τ in Set.Icc (-L) L,
      ((1 - |τ| / L : ℝ) : ℂ) * (Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) *
        C_stat x₁ x₂ τ i₁ i₂) := by
  let νL : Measure ℝ := volume.restrict (Set.Icc 0 L)
  have _ : IsFiniteMeasure νL := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let e (τ : ℝ) : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))
  have hsq : (Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ = (L : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
  have hprod_eq : ∀ s : P_space, windowedFourier L q ω s x₁ i₁ *
      star (windowedFourier L q ω s x₂ i₂) = (L : ℂ)⁻¹ * ∫ p : ℝ × ℝ,
        e (p.1 - p.2) * (q s x₁ p.1 i₁ * star (q s x₂ p.2 i₂)) ∂(νL.prod νL) := fun s ↦ by
    rw [windowedFourier_apply, windowedFourier_apply, Complex.star_def, map_mul, Complex.conj_inv,
      Complex.conj_ofReal, ← integral_conj, mul_mul_mul_comm, hsq, ← integral_prod_mul]
    congr 2 with p; dsimp only [e]; rw [map_mul, mul_mul_mul_comm, ← Complex.exp_conj,
      ← Complex.exp_add]; congr 2; simp [Complex.conj_ofReal]; ring
  rw [correlationKernel_apply]; simp_rw [hprod_eq, integral_const_mul]
  have hexp_int : Integrable (fun z : P_space × (ℝ × ℝ) ↦
      e (z.2.1 - z.2.2) * (q z.1 x₁ z.2.1 i₁ * star (q z.1 x₂ z.2.2 i₂))) (P.prod (νL.prod νL)) :=
    integrable_bdd_exp_mul hq_int (measurable_snd.fst.sub measurable_snd.snd) ω
  rw [← MeasureTheory.integral_prod _ hexp_int, MeasureTheory.integral_prod_symm _ hexp_int]
  have hcongr_p : ∀ p : ℝ × ℝ, (∫ s, e (p.1 - p.2) * (q s x₁ p.1 i₁ * star (q s x₂ p.2 i₂)) ∂P) =
      e (p.1 - p.2) * C_stat x₁ x₂ (p.1 - p.2) i₁ i₂ := fun p ↦ by
    rw [integral_const_mul, ← correlationKernel_apply (q := fun s y ↦ q s y.1 y.2)
      (x₁ := (x₁, p.1)) (x₂ := (x₂, p.2)), hstat.correlationKernel_sub]
  simp_rw [hcongr_p]; rw [MeasureTheory.integral_prod _
    (by simpa only [hcongr_p] using hexp_int.integral_prod_right)]
  dsimp only [νL, e]; rw [setIntegral_square_sub_eq_bartlett hL
    (integrable_bdd_exp_mul hC_int.integrable (θ := fun τ ↦ τ) measurable_id ω),
    ← integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ ?_
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'; push_cast; field_simp [hL_ne]
/-- Asymptotic Wiener–Khinchin theorem (`L → ∞`): the Bartlett estimator converges to CSD. -/
theorem tendsto_bartlett_crossSpectralDensity (C_stat : X → X → ℝ → Matrix ι ι ℂ) (ω : ℝ)
    (x₁ x₂ : X) (i₁ i₂ : ι) (hC_int : Integrable (fun τ ↦ C_stat x₁ x₂ τ i₁ i₂) volume) :
    Filter.Tendsto (fun L : ℝ ↦ ∫ τ in Set.Icc (-L) L, ((1 - |τ| / L : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * C_stat x₁ x₂ τ i₁ i₂))
      Filter.atTop (nhds (crossSpectralDensity C_stat ω x₁ x₂ i₁ i₂)) := by
  let g : ℝ → ℂ := fun τ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * C_stat x₁ x₂ τ i₁ i₂
  have hg_int : Integrable g volume := integrable_bdd_exp_mul hC_int measurable_id ω
  rw [show (fun L : ℝ ↦ ∫ τ in Set.Icc (-L) L, ((1 - |τ| / L : ℝ) : ℂ) * g τ) = fun L : ℝ ↦
      ∫ τ, (Set.Icc (-L) L).indicator (fun τ ↦ ((1 - |τ| / L : ℝ) : ℂ) * g τ) τ from
      funext fun _ ↦ (MeasureTheory.integral_indicator measurableSet_Icc).symm,
    crossSpectralDensity_apply, angularFourier_def]; simp only [smul_eq_mul]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun τ ↦ ‖C_stat x₁ x₂ τ i₁ i₂‖) (Filter.Eventually.of_forall fun L ↦ ?_)
    ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦ Filter.Eventually.of_forall fun τ ↦ ?_)
    hC_int.norm (Filter.Eventually.of_forall fun τ ↦ ?_)
  · have hc : Continuous (fun τ : ℝ ↦ ((1 - |τ| / L : ℝ) : ℂ)) := by fun_prop
    exact (hc.aestronglyMeasurable.mul hg_int.aestronglyMeasurable).indicator measurableSet_Icc
  · by_cases hτ : τ ∈ Set.Icc (-L) L
    · rw [Set.indicator_of_mem hτ, norm_mul, Complex.norm_real, norm_mul, Complex.norm_exp,
        show (-Complex.I * (ω : ℂ) * (τ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
        Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hL).mpr (abs_le.mpr hτ)))]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (by positivity))
    · rw [Set.indicator_of_notMem hτ, norm_zero]; exact norm_nonneg _
  · have hlim : Filter.Tendsto (fun L : ℝ ↦ ((1 - |τ| / L : ℝ) : ℂ) * g τ) Filter.atTop
        (nhds (((1 - 0 : ℝ) : ℂ) * g τ)) := ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id))).mul_const _
    rw [show (((1 - 0 : ℝ) : ℂ) * g τ) = g τ by simp] at hlim
    exact hlim.congr' ((Filter.eventually_ge_atTop |τ|).mono fun L hL ↦
      (Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp hL)) _).symm)
/-- Discrete frequency-domain realization matrix `Q̂_k` formed from `m` blocks of length `d`. -/
def dftBlockMatrix {m d : ℕ} (blocks : Fin m → Fin d → ι → ℂ) (k_freq : ℤ) : Matrix ι (Fin m) ℂ :=
  Matrix.of fun x j ↦ ∑ n : Fin d,
    Complex.exp (-2 * Real.pi * Complex.I * (k_freq : ℂ) * (n.val : ℂ) / (d : ℂ)) * blocks j n x
theorem dftBlockMatrix_def {m d : ℕ} (blocks : Fin m → Fin d → ι → ℂ) (k_freq : ℤ) :
    dftBlockMatrix blocks k_freq = Matrix.of fun x j ↦ ∑ n : Fin d,
      Complex.exp (-2 * Real.pi * Complex.I * (k_freq : ℂ) * (n.val : ℂ) / (d : ℂ)) *
        blocks j n x := by rfl
@[simp] theorem dftBlockMatrix_apply {m d : ℕ} (blocks : Fin m → Fin d → ι → ℂ)
    (k_freq : ℤ) (x : ι) (j : Fin m) : dftBlockMatrix blocks k_freq x j = ∑ n : Fin d,
      Complex.exp (-2 * Real.pi * Complex.I * (k_freq : ℂ) * (n.val : ℂ) / (d : ℂ)) *
        blocks j n x := by rfl
/-- The discrete sample cross-spectral density built from DFT block realizations is Hermitian. -/
theorem isHermitian_sampleCorrelation_dftBlockMatrix {m d : ℕ} (blocks : Fin m → Fin d → ι → ℂ)
    (k_freq : ℤ) : (sampleCorrelation (dftBlockMatrix blocks k_freq)).IsHermitian :=
  isHermitian_sampleCorrelation (dftBlockMatrix blocks k_freq)
/-- The discrete sample cross-spectral density built from DFT block realizations is PSD. -/
theorem posSemidef_sampleCorrelation_dftBlockMatrix [Finite ι] {m d : ℕ}
    (blocks : Fin m → Fin d → ι → ℂ) (k_freq : ℤ) :
    (sampleCorrelation (dftBlockMatrix blocks k_freq)).PosSemidef :=
  posSemidef_sampleCorrelation (dftBlockMatrix blocks k_freq)
end WienerKhinchinAndDFT

section LongTimeLimitToSPOD
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- Infinite-horizon stationary space-time POD operator as spatial integral of convolutions. -/
theorem stationary_stpod_eq_convolution (μ : Measure X) [SFinite μ]
    (C_stat : X → X → ℝ → Matrix ι ι ℂ) (W : X → Matrix ι ι ℂ) (φ : X → ℝ → ι → ℂ)
    (x₁ : X) (t₁ : ℝ) (i₁ : ι) (hint : ∀ j : ι, Integrable (fun z₂ : X × ℝ ↦
      C_stat x₁ z₂.1 (t₁ - z₂.2) i₁ j * (W z₂.1 *ᵥ φ z₂.1 z₂.2) j) (μ.prod volume)) :
    correlationIntegralOp (μ.prod volume) (fun z₁ z₂ ↦ C_stat z₁.1 z₂.1 (z₁.2 - z₂.2))
        (fun z ↦ W z.1) (fun z ↦ φ z.1 z.2) (x₁, t₁) i₁ =
      ∫ x₂, (∑ j : ι, MeasureTheory.convolution (fun τ ↦ C_stat x₁ x₂ τ i₁ j)
        (fun t₂ ↦ (W x₂ *ᵥ φ x₂ t₂) j) (ContinuousLinearMap.mul ℂ ℂ) volume t₁) ∂μ := by
  have hconv : ∀ j : ι, Integrable (fun x₂ : X ↦ MeasureTheory.convolution
      (fun τ ↦ C_stat x₁ x₂ τ i₁ j) (fun t₂ ↦ (W x₂ *ᵥ φ x₂ t₂) j)
      (ContinuousLinearMap.mul ℂ ℂ) volume t₁) μ := fun j ↦ by
    simpa only [MeasureTheory.convolution_mul_swap] using (hint j).integral_prod_left
  rw [correlationIntegralOp_apply, show (fun z : X × ℝ ↦
      (C_stat x₁ z.1 (t₁ - z.2) *ᵥ (W z.1 *ᵥ φ z.1 z.2)) i₁) = fun z ↦
      ∑ j, C_stat x₁ z.1 (t₁ - z.2) i₁ j * (W z.1 *ᵥ φ z.1 z.2) j from funext fun _ ↦ rfl,
    integral_finsetSum Finset.univ (fun j _ ↦ hint j),
    integral_finsetSum Finset.univ (fun j _ ↦ hconv j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [MeasureTheory.integral_prod _ (hint j)]
  congr 1 with x₂; simp only [MeasureTheory.convolution_mul_swap]
/-- Temporal Fourier transform of a stationary space-time POD eigenmode satisfies the SPOD
integral eigenvalue equation at every frequency `ω : ℝ`. -/
theorem angularFourier_stationary_stpod_eigenmode {μ : Measure X} [SFinite μ]
    (C_stat : X → X → ℝ → Matrix ι ι ℂ) (W : X → Matrix ι ι ℂ) (φ : X → ℝ → ι → ℂ) (ev : ℂ)
    (x₁ : X) (heig : ∀ t₁ : ℝ, correlationIntegralOp (μ.prod volume)
      (fun z₁ z₂ ↦ C_stat z₁.1 z₂.1 (z₁.2 - z₂.2)) (fun z ↦ W z.1) (fun z ↦ φ z.1 z.2) (x₁, t₁) =
      ev • φ x₁ t₁)
    (hC_int : ∀ x₂ i₁ j, Integrable (fun τ ↦ C_stat x₁ x₂ τ i₁ j) volume)
    (hφ_int : ∀ x₂, Integrable (fun t ↦ φ x₂ t) volume)
    (hG_int : ∀ i₁ j, Integrable (fun p : (ℝ × X) × ℝ ↦
      C_stat x₁ p.1.2 (p.1.1 - p.2) i₁ j * (W p.1.2 *ᵥ φ p.1.2 p.2) j)
      ((volume.prod μ).prod volume)) (ω : ℝ) :
    correlationIntegralOp μ (crossSpectralDensity C_stat ω) W
      (fun x ↦ angularFourier (fun t ↦ φ x t) ω) x₁ =
      ev • (fun i ↦ angularFourier (fun t ↦ φ x₁ t i) ω) := by
  ext i₁; simp only [correlationIntegralOp_apply, Pi.smul_apply, smul_eq_mul]
  let conv (x₂ : X) (j : ι) := MeasureTheory.convolution (fun τ ↦ C_stat x₁ x₂ τ i₁ j)
    (fun t₂ ↦ (W x₂ *ᵥ φ x₂ t₂) j) (ContinuousLinearMap.mul ℂ ℂ) volume
  have hmp : MeasurePreserving MeasurableEquiv.prodAssoc.symm
      ((volume : Measure ℝ).prod (μ.prod (volume : Measure ℝ)))
      (((volume : Measure ℝ).prod μ).prod (volume : Measure ℝ)) :=
    ⟨MeasurableEquiv.prodAssoc.symm.measurable, by
      rw [← Measure.prodAssoc_prod (μ := (volume : Measure ℝ)) (ν := μ) (τ := volume),
        Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable]; simp⟩
  have hae_t₁ : ∀ᵐ t₁ : ℝ ∂volume, ∀ j : ι, Integrable (fun z₂ : X × ℝ ↦
      C_stat x₁ z₂.1 (t₁ - z₂.2) i₁ j * (W z₂.1 *ᵥ φ z₂.1 z₂.2) j) (μ.prod volume) :=
    Filter.eventually_all.mpr fun j ↦ ((hmp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr (hG_int i₁ j)).prod_right_ae
  have hconv_int : ∀ j : ι, Integrable (fun q : ℝ × X ↦ conv q.2 j q.1) (volume.prod μ) :=
    fun j ↦ by simpa only [conv, MeasureTheory.convolution_mul_swap] using
      (hG_int i₁ j).integral_prod_left
  have hconv_prod : ∀ j : ι, Integrable (fun q : ℝ × X ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (q.1 : ℂ)) * conv q.2 j q.1) (volume.prod μ) :=
    fun j ↦ integrable_bdd_exp_mul (hconv_int j) measurable_fst ω
  have hrhs : ev * angularFourier (fun t ↦ φ x₁ t i₁) ω = ∫ t₁ : ℝ, ∑ j : ι,
      ∫ x₂, Complex.exp (-Complex.I * (ω : ℂ) * (t₁ : ℂ)) * conv x₂ j t₁ ∂μ := by
    rw [angularFourier_def]; simp only [smul_eq_mul]; rw [← integral_const_mul]
    have hae := hae_t₁.and (Filter.eventually_all.mpr fun j ↦ (hconv_int j).prod_right_ae)
    refine integral_congr_ae (hae.mono fun t₁ ⟨ht₁, hc⟩ ↦ ?_); dsimp only
    have he := congr_fun (heig t₁) i₁; simp only [Pi.smul_apply, smul_eq_mul] at he
    rw [show ev * (Complex.exp (-Complex.I * (ω : ℂ) * (t₁ : ℂ)) * φ x₁ t₁ i₁) =
        Complex.exp (-Complex.I * (ω : ℂ) * (t₁ : ℂ)) * (ev * φ x₁ t₁ i₁) by ring,
      ← he, stationary_stpod_eq_convolution μ C_stat W φ x₁ t₁ i₁ ht₁,
      integral_finsetSum Finset.univ (fun j _ ↦ hc j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  rw [hrhs, integral_finsetSum Finset.univ (fun j _ ↦ (hconv_prod j).integral_prod_left)]
  have hconv_ft : ∀ x₂ j, (∫ y : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (y : ℂ)) * conv x₂ j y) =
      crossSpectralDensity C_stat ω x₁ x₂ i₁ j *
        (W x₂ *ᵥ angularFourier (fun t ↦ φ x₂ t) ω) j := fun x₂ j ↦ by
    let L : (ι → ℂ) →L[ℂ] ℂ := ∑ k : ι, W x₂ j k • ContinuousLinearMap.proj (R := ℂ) k
    have hL : ∀ v : ι → ℂ, L v = (W x₂ *ᵥ v) j := fun v ↦ by simp [L, Matrix.mulVec, dotProduct]
    have hWφ : Integrable (fun t₂ ↦ (W x₂ *ᵥ φ x₂ t₂) j) volume := by
      simpa only [hL] using L.integrable_comp (hφ_int x₂)
    rw [show (∫ y : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (y : ℂ)) * conv x₂ j y) =
        angularFourier (conv x₂ j) ω by rw [angularFourier_def]; simp only [smul_eq_mul],
      angularFourier_eq_fourier, Real.fourier_mul_convolution_eq (hC_int x₂ i₁ j) hWφ,
      ← angularFourier_eq_fourier, ← angularFourier_eq_fourier, crossSpectralDensity_apply,
      show (fun t₂ ↦ (W x₂ *ᵥ φ x₂ t₂) j) = fun t₂ ↦ L (φ x₂ t₂) from funext fun _ ↦ (hL _).symm,
      angularFourier_clm_comp L (hφ_int x₂) ω, hL]
  have hswap : (∑ j : ι, ∫ t₁ : ℝ, ∫ x₂,
      Complex.exp (-Complex.I * (ω : ℂ) * (t₁ : ℂ)) * conv x₂ j t₁ ∂μ) = ∑ j : ι, ∫ x₂,
      crossSpectralDensity C_stat ω x₁ x₂ i₁ j *
        (W x₂ *ᵥ angularFourier (fun t ↦ φ x₂ t) ω) j ∂μ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← MeasureTheory.integral_prod _ (hconv_prod j),
        MeasureTheory.integral_prod_symm _ (hconv_prod j)]
      exact congr_arg _ (funext fun x₂ ↦ hconv_ft x₂ j)
  have hterm : ∀ j : ι, Integrable (fun x₂ ↦ crossSpectralDensity C_stat ω x₁ x₂ i₁ j *
      (W x₂ *ᵥ angularFourier (fun t ↦ φ x₂ t) ω) j) μ := fun j ↦ by
    simpa only [hconv_ft _ j] using (hconv_prod j).integral_prod_right
  rw [hswap, show (fun x₂ : X ↦
        (crossSpectralDensity C_stat ω x₁ x₂ *ᵥ (W x₂ *ᵥ angularFourier (fun t ↦ φ x₂ t) ω)) i₁) =
      fun x₂ : X ↦ ∑ j : ι, crossSpectralDensity C_stat ω x₁ x₂ i₁ j *
        (W x₂ *ᵥ angularFourier (fun t ↦ φ x₂ t) ω) j from funext fun _ ↦ rfl]
  exact integral_finsetSum Finset.univ (fun j _ ↦ hterm j)
/-- Pure-frequency harmonic space-time mode `e^{i ω₀ t} • ψ(x)`. -/
def harmonicSpaceTimeMode {ι X : Type*} (ω₀ : ℝ) (ψ : X → ι → ℂ) (x : X) (t : ℝ) : ι → ℂ :=
  Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) • ψ x
theorem harmonicSpaceTimeMode_def {ι X : Type*} (ω₀ : ℝ) (ψ : X → ι → ℂ) (x : X) (t : ℝ) :
    harmonicSpaceTimeMode ω₀ ψ x t = Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) • ψ x := by rfl
@[simp] theorem harmonicSpaceTimeMode_apply {ι X : Type*} (ω₀ : ℝ) (ψ : X → ι → ℂ) (x : X) (t : ℝ)
    (i : ι) : harmonicSpaceTimeMode ω₀ ψ x t i =
      Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) * ψ x i := by rfl
private theorem harmonicSpaceTimeMode_integral_eq (μ : Measure X)
    (C_stat : X → X → ℝ → Matrix ι ι ℂ) (W : X → Matrix ι ι ℂ) (ω₀ : ℝ) (ψ : X → ι → ℂ)
    (x₁ : X) (t₁ : ℝ) (i₁ : ι) (hC_int : ∀ x₂ j, Integrable (fun τ ↦ C_stat x₁ x₂ τ i₁ j)) :
    (∫ x₂, (∫ t₂ : ℝ, (C_stat x₁ x₂ (t₁ - t₂) *ᵥ
        (W x₂ *ᵥ harmonicSpaceTimeMode ω₀ ψ x₂ t₂)) i₁) ∂μ) =
      Complex.exp (Complex.I * (ω₀ : ℂ) * (t₁ : ℂ)) *
        correlationIntegralOp μ (crossSpectralDensity C_stat ω₀) W ψ x₁ i₁ := by
  rw [correlationIntegralOp_apply, ← integral_const_mul]; congr 1 with x₂
  rw [show (fun t : ℝ ↦ (C_stat x₁ x₂ (t₁ - t) *ᵥ
        (W x₂ *ᵥ harmonicSpaceTimeMode ω₀ ψ x₂ t)) i₁) = fun t : ℝ ↦
      Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) * (C_stat x₁ x₂ (t₁ - t) *ᵥ (W x₂ *ᵥ ψ x₂)) i₁
      from funext fun _ ↦ by
        rw [harmonicSpaceTimeMode_def, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply,
          smul_eq_mul], ← MeasureTheory.integral_sub_left_eq_self _ volume t₁,
    show (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω₀ : ℂ) * ((t₁ - τ : ℝ) : ℂ)) *
        (C_stat x₁ x₂ (t₁ - (t₁ - τ)) *ᵥ (W x₂ *ᵥ ψ x₂)) i₁) =
      fun τ : ℝ ↦ Complex.exp (Complex.I * (ω₀ : ℂ) * (t₁ : ℂ)) *
        ∑ j : ι, (Complex.exp (-Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * C_stat x₁ x₂ τ i₁ j) *
          (W x₂ *ᵥ ψ x₂) j from funext fun τ ↦ by
      rw [sub_sub_cancel, Matrix.mulVec, dotProduct, Finset.mul_sum,
        show Complex.exp (Complex.I * (ω₀ : ℂ) * ((t₁ - τ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (ω₀ : ℂ) * (t₁ : ℂ)) *
            Complex.exp (-Complex.I * (ω₀ : ℂ) * (τ : ℂ)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, integral_const_mul]; congr 1
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_bdd_exp_mul (hC_int x₂ j) (θ := fun τ ↦ τ) measurable_id ω₀).mul_const
      ((W x₂ *ᵥ ψ x₂) j)]
  simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, crossSpectralDensity_apply, angularFourier_def]; simp only [smul_eq_mul]
/-- Bidirectional harmonic equivalence between infinite-horizon stationary ST-POD and SPOD. -/
theorem harmonicSpaceTimeMode_eigenmode_iff_spod (μ : Measure X)
    (C_stat : X → X → ℝ → Matrix ι ι ℂ) (W : X → Matrix ι ι ℂ) (ω₀ : ℝ) (ψ : X → ι → ℂ) (ev : ℂ)
    (hC_int : ∀ x₁ x₂ i₁ j, Integrable (fun τ ↦ C_stat x₁ x₂ τ i₁ j) volume) :
    (∀ x₁ t₁ i₁, ∫ x₂, (∫ t₂ : ℝ, (C_stat x₁ x₂ (t₁ - t₂) *ᵥ
        (W x₂ *ᵥ harmonicSpaceTimeMode ω₀ ψ x₂ t₂)) i₁) ∂μ =
      ev * harmonicSpaceTimeMode ω₀ ψ x₁ t₁ i₁) ↔
    (∀ x₁, correlationIntegralOp μ (crossSpectralDensity C_stat ω₀) W ψ x₁ = ev • ψ x₁) := by
  refine ⟨fun hst x₁ ↦ ?_, fun hspod x₁ t₁ i₁ ↦ ?_⟩
  · ext i₁; have h0 := hst x₁ 0 i₁
    rw [harmonicSpaceTimeMode_integral_eq μ C_stat W ω₀ ψ x₁ 0 i₁ (fun x₂ j ↦ hC_int x₁ x₂ i₁ j),
      harmonicSpaceTimeMode_apply] at h0; simpa [Pi.smul_apply, smul_eq_mul] using h0
  · rw [harmonicSpaceTimeMode_integral_eq μ C_stat W ω₀ ψ x₁ t₁ i₁ (fun x₂ j ↦ hC_int x₁ x₂ i₁ j),
      congr_fun (hspod x₁) i₁, harmonicSpaceTimeMode_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Spectral energy density `‖φ̂(ω)‖_W²` of a space-time mode `φ` at angular frequency `ω`. -/
def modeSpectralEnergy (μ : Measure X) (W : X → Matrix ι ι ℂ) (φ : X → ℝ → ι → ℂ) (ω : ℝ) : ℝ :=
  contWeightedNormSq μ W (fun x ↦ angularFourier (fun t ↦ φ x t) ω)
theorem modeSpectralEnergy_def (μ : Measure X) (W : X → Matrix ι ι ℂ) (φ : X → ℝ → ι → ℂ)
    (ω : ℝ) : modeSpectralEnergy μ W φ ω =
      contWeightedNormSq μ W (fun x ↦ angularFourier (fun t ↦ φ x t) ω) := by rfl
/-- Nonnegativity of `modeSpectralEnergy` when `W` is a.e. positive semidefinite. -/
theorem modeSpectralEnergy_nonneg {μ : Measure X} {W : X → Matrix ι ι ℂ}
    (hW : ∀ᵐ x ∂μ, (W x).PosSemidef) (φ : X → ℝ → ι → ℂ) (ω : ℝ) :
    0 ≤ modeSpectralEnergy μ W φ ω :=
  contWeightedNormSq_nonneg hW (fun x ↦ angularFourier (fun t ↦ φ x t) ω)
end LongTimeLimitToSPOD

section ShortTimeLimitToSpaceOnlyPOD
variable {𝕜 ι X : Type*} [RCLike 𝕜] [Fintype ι] [MeasurableSpace X]

private theorem contWeightedInner_const_time_Icc (μ : Measure X) [SFinite μ]
    (Wx : X → Matrix ι ι 𝕜) (f g : X → ι → 𝕜) {T : ℝ} (hT : 0 ≤ T) :
    contWeightedInner (μ.prod (volume.restrict (Set.Icc 0 T))) (fun z ↦ Wx z.1)
      (fun z ↦ f z.1) (fun z ↦ g z.1) = ((T : ℝ) : 𝕜) * contWeightedInner μ Wx f g := by
  rw [contWeightedInner_def, contWeightedInner_def, show (fun z : X × ℝ ↦
      weightedInner (Wx z.1) (f z.1) (g z.1)) = fun z : X × ℝ ↦
      weightedInner (Wx z.1) (f z.1) (g z.1) * (fun _ : ℝ ↦ (1 : 𝕜)) z.2 by ext z; simp,
    MeasureTheory.integral_prod_mul (fun x ↦ weightedInner (Wx x) (f x) (g x)) (fun _ ↦ (1 : 𝕜)),
    MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hT, sub_zero,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, mul_one, mul_comm]
/-- Space-time squared `W`-norm of a time-constant mode on `X × [0, T]` equals `T * ‖φx‖_Wx²`. -/
theorem contWeightedNormSq_const_time_Icc (μ : Measure X) [SFinite μ] (Wx : X → Matrix ι ι 𝕜)
    (φx : X → ι → 𝕜) {T : ℝ} (hT : 0 ≤ T) :
    contWeightedNormSq (μ.prod (volume.restrict (Set.Icc 0 T))) (fun z ↦ Wx z.1) (fun z ↦ φx z.1)
      = T * contWeightedNormSq μ Wx φx := by
  rw [contWeightedNormSq_def, contWeightedInner_const_time_Icc μ Wx φx φx hT,
    RCLike.re_ofReal_mul, contWeightedNormSq_def]
/-- Forward short-time lift of space-only POD eigenmode `φx` to `[0, T]` with `T * ev`. -/
theorem shortTime_const_mode_eigenmode (μ : Measure X) [SFinite μ] (Cx : X → X → Matrix ι ι 𝕜)
    (Wx : X → Matrix ι ι 𝕜) (φx : X → ι → 𝕜) (ev : 𝕜) {T : ℝ} (hT : 0 ≤ T)
    (heig : ∀ x₁, correlationIntegralOp μ Cx Wx φx x₁ = ev • φx x₁) (x₁ : X) (t₁ : ℝ) :
    correlationIntegralOp (μ.prod (volume.restrict (Set.Icc 0 T))) (fun z₁ z₂ ↦ Cx z₁.1 z₂.1)
        (fun z ↦ Wx z.1) (fun z ↦ φx z.1) (x₁, t₁) = (((T : ℝ) : 𝕜) * ev) • φx x₁ ∧
      (fun i₁ ↦ ∫ _ in Set.Icc 0 T, ∫ x₂, (Cx x₁ x₂ *ᵥ (Wx x₂ *ᵥ φx x₂)) i₁ ∂μ) =
        (((T : ℝ) : 𝕜) * ev) • φx x₁ := by
  refine ⟨?_, ?_⟩ <;> ext i₁
  · rw [correlationIntegralOp_apply, show (fun z₂ : X × ℝ ↦
        (Cx x₁ z₂.1 *ᵥ (Wx z₂.1 *ᵥ φx z₂.1)) i₁) = fun z₂ : X × ℝ ↦
        (Cx x₁ z₂.1 *ᵥ (Wx z₂.1 *ᵥ φx z₂.1)) i₁ * (fun _ : ℝ ↦ (1 : 𝕜)) z₂.2 by ext z₂; simp,
      integral_prod_mul (fun x₂ ↦ (Cx x₁ x₂ *ᵥ (Wx x₂ *ᵥ φx x₂)) i₁) (fun _ ↦ 1),
      setIntegral_const, Real.volume_real_Icc_of_le hT, sub_zero, ← correlationIntegralOp_apply,
      congr_fun (heig x₁) i₁, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [setIntegral_const, Real.volume_real_Icc_of_le hT, sub_zero, ← correlationIntegralOp_apply,
      congr_fun (heig x₁) i₁, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Converse short-time reduction: any `[0, T]` eigenmode with `μ_ev ≠ 0` is time-constant. -/
theorem shortTime_eigenmode_time_const (μ : Measure X) (Cx : X → X → Matrix ι ι 𝕜)
    (Wx : X → Matrix ι ι 𝕜) (φ : X → ℝ → ι → 𝕜) {μ_ev : 𝕜} (hμ_ev : μ_ev ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    (heig : ∀ x₁, ∀ t₁ ∈ Set.Icc 0 T, (fun i₁ ↦ ∫ t₂ in Set.Icc 0 T,
      ∫ x₂, (Cx x₁ x₂ *ᵥ (Wx x₂ *ᵥ φ x₂ t₂)) i₁ ∂μ) = μ_ev • φ x₁ t₁) :
    (∀ x, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, φ x t₁ = φ x t₂) ∧
      (∀ x₁, ((T : ℝ) : 𝕜) • correlationIntegralOp μ Cx Wx (fun x ↦ φ x 0) x₁ =
        μ_ev • φ x₁ 0) := by
  have hconst : ∀ x, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, φ x t₁ = φ x t₂ :=
    fun x t₁ h₁ t₂ h₂ ↦ funext fun i ↦ mul_left_cancel₀ hμ_ev
      (congr_fun ((heig x t₁ h₁).symm.trans (heig x t₂ h₂)) i)
  refine ⟨hconst, fun x₁ ↦ ?_⟩; have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_refl 0, hT⟩
  ext i₁; rw [← congr_fun (heig x₁ 0 h0) i₁]; symm
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₂ ht₂ ↦
      congr_arg _ (funext fun x₂ ↦ by rw [hconst x₂ t₂ ht₂ 0 h0]),
    MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hT, sub_zero,
    ← correlationIntegralOp_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), Pi.smul_apply]
/-- Zero-time-average modes lie in the kernel of the short-time constant-correlation operator. -/
theorem shortTime_zero_avg_kernel {μ : Measure X} [SFinite μ] (Cx : X → X → Matrix ι ι 𝕜)
    (Wx : X → Matrix ι ι 𝕜) (φ : X → ℝ → ι → 𝕜) (T : ℝ) (x₁ : X) (i₁ : ι)
    (hzero : ∀ x k, ∫ t in Set.Icc 0 T, φ x t k = 0) (hint : ∀ j k : ι, Integrable
      (fun p : ℝ × X ↦ Cx x₁ p.2 i₁ j * (Wx p.2 j k * φ p.2 p.1 k))
      ((volume.restrict (Set.Icc 0 T)).prod μ)) :
    (∫ t₂ in Set.Icc 0 T, ∫ x₂, (Cx x₁ x₂ *ᵥ (Wx x₂ *ᵥ φ x₂ t₂)) i₁ ∂μ) = 0 := by
  let νT : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hsum : Integrable (fun p ↦ (Cx x₁ p.2 *ᵥ (Wx p.2 *ᵥ φ p.2 p.1)) i₁) (νT.prod μ) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k
  change (∫ t₂, ∫ x₂, (Cx x₁ x₂ *ᵥ (Wx x₂ *ᵥ φ x₂ t₂)) i₁ ∂μ ∂νT) = 0
  rw [← MeasureTheory.integral_prod _ hsum]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [integral_finsetSum _ fun k _ ↦ hint j k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [MeasureTheory.integral_prod_symm _ (hint j k)]
  have hz : ∀ x₂ : X, (∫ t₂ in Set.Icc 0 T, Cx x₁ x₂ i₁ j * (Wx x₂ j k * φ x₂ t₂ k)) = 0 :=
    fun x₂ ↦ by rw [show (fun t₂ : ℝ ↦ Cx x₁ x₂ i₁ j * (Wx x₂ j k * φ x₂ t₂ k)) =
      fun t₂ : ℝ ↦ (Cx x₁ x₂ i₁ j * Wx x₂ j k) * φ x₂ t₂ k from funext fun _ ↦ by ring,
      integral_const_mul, hzero x₂ k, mul_zero]
  simp only [hz, integral_zero]
/-- Rescaled short-time Rayleigh energy limit (`T → 0⁺`) to space-only POD energy at `t = 0`. -/
theorem shortTime_tendsto_contPODEnergy {P_space : Type*} [MeasurableSpace P_space]
    {P : Measure P_space} {μ : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure μ]
    (Wx : X → Matrix ι ι 𝕜) (q : P_space → X → ℝ → ι → 𝕜) (φx : X → ι → 𝕜)
    (hq_meas : ∀ i, Measurable (fun p : P_space × X × ℝ ↦ q p.1 p.2.1 p.2.2 i))
    (hW_meas : ∀ i j, Measurable (fun x ↦ Wx x i j)) (hφ_meas : ∀ i, Measurable (fun x ↦ φx x i))
    (hq_cont : ∀ s x i, ContinuousAt (fun t ↦ q s x t i) 0)
    (hbdd : ∃ C : ℝ, ∀ s x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      ‖Wx x i j‖ ≤ C ∧ ‖φx x i‖ ≤ C ∧ ‖q s x t i‖ ≤ C) :
    Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * contPODEnergy P (μ.prod (volume.restrict (Set.Icc 0 T)))
      (fun z ↦ Wx z.1) (fun s z ↦ q s z.1 z.2) (fun z ↦ φx z.1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (contPODEnergy P μ Wx (fun s x ↦ q s x 0) φx)) := by
  rcases hbdd with ⟨C, hC⟩; let B : ℝ := max C 0
  have hB0 : 0 ≤ B := le_max_right C 0; have hCB : C ≤ B := le_max_left C 0
  let M : ℝ := (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (B * (B * B)))
  let g : P_space → X → ℝ → 𝕜 := fun s x t ↦ weightedInner (Wx x) (q s x t) (φx x)
  have hg_meas : Measurable (fun p : P_space × X × ℝ ↦ g p.1 p.2.1 p.2.2) := by
    simp only [g, weightedInner_apply, Matrix.mulVec, dotProduct]; fun_prop
  have hg_bnd : ∀ s x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g s x t‖ ≤ M := fun s x t ht ↦ by
    simp only [g, weightedInner_apply, Matrix.mulVec, dotProduct]
    refine (norm_sum_le Finset.univ _).trans ?_
    have hi : ∀ i ∈ Finset.univ, ‖star (φx x i) * ∑ j : ι, Wx x i j * q s x t j‖ ≤
        (Fintype.card ι : ℝ) * (B * (B * B)) := fun i _ ↦ by
      rw [norm_mul, norm_star]
      have hj : ‖∑ j : ι, Wx x i j * q s x t j‖ ≤ (Fintype.card ι : ℝ) * (B * B) :=
        (norm_sum_le Finset.univ _).trans (by
          simpa [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ
            (fun j ↦ ‖Wx x i j * q s x t j‖) (B * B) fun j _ ↦ by
              rw [norm_mul]; exact mul_le_mul ((hC s x t ht i j).1.trans hCB)
                ((hC s x t ht j j).2.2.trans hCB) (norm_nonneg _) hB0)
      exact (mul_le_mul ((hC s x t ht i i).2.1.trans hCB) hj (norm_nonneg _) hB0).trans_eq
        (by ring)
    simpa [M, Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ _ _ hi
  let ν01 : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have _ : IsFiniteMeasure ν01 := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let ν : Measure (X × ℝ) := μ.prod ν01; let F (s : P_space) (T : ℝ) := ∫ z, g s z.1 (T * z.2) ∂ν
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) := Ioo_mem_nhdsGT zero_lt_one
  have hF_ae : ∀ s, ∀ T ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ z ∂ν, ‖g s z.1 (T * z.2)‖ ≤ M := fun s T hT ↦
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)).mono fun z hz ↦
      hg_bnd s z.1 (T * z.2) ⟨mul_nonneg hT.1.le hz.1,
        (mul_le_mul hT.2.le hz.2 hz.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hF_scale : ∀ T ∈ Set.Ioo (0 : ℝ) 1, ∀ s, F s T = (T : ℝ)⁻¹ • contWeightedInner
      (μ.prod (volume.restrict (Set.Icc 0 T))) (fun z ↦ Wx z.1) (fun z ↦ q s z.1 z.2)
      (fun z ↦ φx z.1) := fun T hT s ↦ by
    let νT : Measure ℝ := volume.restrict (Set.Icc 0 T)
    have _ : IsFiniteMeasure νT := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
    have hint1 : Integrable (fun z : X × ℝ ↦ g s z.1 (T * z.2)) ν := Integrable.of_bound
      (hg_meas.comp (by fun_prop : Measurable fun z : X × ℝ ↦ (s, z.1, T * z.2))
        ).aestronglyMeasurable M (hF_ae s T hT)
    have hint2 : Integrable (fun z : X × ℝ ↦ g s z.1 z.2) (μ.prod νT) := Integrable.of_bound
      (hg_meas.comp (by fun_prop : Measurable fun z : X × ℝ ↦ (s, z.1, z.2))
        ).aestronglyMeasurable M ((Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Icc)).mono fun z hz ↦
          hg_bnd s z.1 z.2 ⟨hz.1, hz.2.trans hT.2.le⟩)
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ ∫ x, g s x t ∂μ) hT.1.ne'; simp only [mul_zero, mul_one] at hcomp
    rw [contWeightedInner_def, MeasureTheory.integral_prod_symm (fun z ↦ g s z.1 z.2) hint2]
    dsimp only [F, ν, ν01, νT]; rw [MeasureTheory.integral_prod_symm
      (fun z : X × ℝ ↦ g s z.1 (T * z.2)) hint1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, hcomp,
      intervalIntegral.integral_of_le hT.1.le, ← integral_Icc_eq_integral_Ioc]
  have hF0 : ∀ s, F s 0 = contWeightedInner μ Wx (fun x ↦ q s x 0) φx := fun s ↦ by
    dsimp only [F, ν, ν01, g]; simp only [zero_mul, ← contWeightedInner_def]
    rw [contWeightedInner_const_time_Icc μ Wx (fun x ↦ q s x 0) φx zero_le_one]; simp
  have hF_lim : ∀ s, Filter.Tendsto (F s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F s 0)) := fun s ↦ by
    refine MeasureTheory.tendsto_integral_filter_of_norm_le_const (Filter.Eventually.of_forall
      fun T ↦ (hg_meas.comp (by fun_prop : Measurable fun z : X × ℝ ↦ (s, z.1, T * z.2))
        ).aestronglyMeasurable) ⟨M, Filter.eventually_of_mem hIoo (hF_ae s)⟩
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hc : Continuous (fun u : ι → 𝕜 ↦ weightedInner (Wx z.1) u (φx z.1)) := by
      rw [show (fun u : ι → 𝕜 ↦ weightedInner (Wx z.1) u (φx z.1)) = fun u ↦
        ∑ i : ι, star (φx z.1 i) * ∑ j : ι, Wx z.1 i j * u j by
          ext u; simp [weightedInner_apply, Matrix.mulVec, dotProduct]]; fun_prop
    have ht0 : Filter.Tendsto (fun T : ℝ ↦ T * z.2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun T : ℝ ↦ T * z.2).tendsto 0)
    dsimp only [g]; rw [zero_mul]
    exact (hc.continuousAt.comp (continuousAt_pi.mpr (hq_cont s z.1))).tendsto.comp ht0
  have htend_P : Filter.Tendsto (fun T : ℝ ↦ ∫ s, ‖F s T‖ ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ s, ‖F s 0‖ ^ 2 ∂P)) := by
    refine MeasureTheory.tendsto_integral_filter_of_norm_le_const
      (Filter.Eventually.of_forall fun T ↦ ?_) ⟨(ν.real Set.univ * M) ^ 2, ?_⟩
      (Filter.Eventually.of_forall fun s ↦ ((continuous_pow 2).continuousAt.tendsto.comp
        (continuous_norm.continuousAt.tendsto.comp (hF_lim s))))
    · have hFm := (StronglyMeasurable.integral_prod_right' (ν := ν) (hg_meas.comp
        (by fun_prop : Measurable fun p : P_space × (X × ℝ) ↦ (p.1, p.2.1, T * p.2.2))
          ).stronglyMeasurable).measurable
      exact ((continuous_pow 2).measurable.comp (continuous_norm.measurable.comp hFm)
        ).aestronglyMeasurable
    · refine Filter.eventually_of_mem hIoo fun T hT ↦ Filter.Eventually.of_forall fun s ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [mul_comm] using norm_integral_le_of_norm_le_const (hF_ae s T hT)) 2
  rw [contPODEnergy_def, show (∫ s, ‖contWeightedInner μ Wx (fun x ↦ q s x 0) φx‖ ^ 2 ∂P) =
      ∫ s, ‖F s 0‖ ^ 2 ∂P from congr_arg _ (funext fun s ↦ by rw [hF0 s])]
  refine (htend_P.const_mul (contWeightedNormSq μ Wx φx)⁻¹).congr'
    (Filter.eventually_of_mem hIoo fun T hT ↦ ?_)
  dsimp only; rw [contPODEnergy_def, contWeightedNormSq_const_time_Icc μ Wx φx hT.1.le,
    show (∫ s, ‖F s T‖ ^ 2 ∂P) = (T⁻¹) ^ 2 * ∫ s, ‖contWeightedInner
      (μ.prod (volume.restrict (Set.Icc 0 T))) (fun z ↦ Wx z.1) (fun z ↦ q s z.1 z.2)
      (fun z ↦ φx z.1)‖ ^ 2 ∂P by
      rw [← integral_const_mul]; congr 1 with s
      rw [hF_scale T hT s, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT.1), mul_pow],
    mul_inv]; ring
end ShortTimeLimitToSpaceOnlyPOD

section JointNonVacuity
/-- Intended-domain joint non-vacuity on `ι = Fin 2` and `X = Fin 2` simultaneously inhabiting
wide-sense stationarity, asymptotic Wiener–Khinchin convergence, nonzero SPOD and harmonic
long-time ST-POD eigenmodes with positive eigenvalue, and the `T → 0⁺` Rayleigh energy limit. -/
theorem joint_spectral_and_limits_nonvacuity :
    ∃ (P : Measure ℝ) (_ : IsFiniteMeasure P) (q : ℝ → Fin 2 → ℝ → Fin 2 → ℂ)
      (C₀ : Fin 2 → Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → Fin 2 → ℂ) (ev : ℝ),
      P ≠ 0 ∧ ψ ≠ 0 ∧ 0 < ev ∧ IsWideSenseStationary P q C₀ ∧
      (∀ (ω : ℝ) x₁ x₂ i₁ i₂, Filter.Tendsto (fun L : ℝ ↦ ∫ τ in Set.Icc (-L) L,
          ((1 - |τ| / L : ℝ) : ℂ) * (Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) *
            C₀ x₁ x₂ τ i₁ i₂)) Filter.atTop (nhds (crossSpectralDensity C₀ ω x₁ x₂ i₁ i₂))) ∧
      (∀ x₁, correlationIntegralOp Measure.count (crossSpectralDensity C₀ 0) W ψ x₁ =
        (ev : ℂ) • ψ x₁) ∧
      (∀ x₁ t₁ i₁, ∫ x₂, (∫ t₂ : ℝ, (C₀ x₁ x₂ (t₁ - t₂) *ᵥ (W x₂ *ᵥ harmonicSpaceTimeMode 0 ψ x₂
        t₂)) i₁) ∂Measure.count = (ev : ℂ) * harmonicSpaceTimeMode 0 ψ x₁ t₁ i₁) ∧
      Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * contPODEnergy P
        (Measure.count.prod (volume.restrict (Set.Icc 0 T))) (fun z ↦ W z.1)
        (fun ξ z ↦ q ξ z.1 z.2) (fun z ↦ ψ z.1)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (contPODEnergy P Measure.count W (fun ξ x ↦ q ξ x 0) ψ)) := by
  let P : Measure ℝ := volume.withDensity fun ξ : ℝ ↦ ENNReal.ofReal (Real.exp (-1 * ξ ^ 2))
  have hP_univ : P Set.univ = ENNReal.ofReal (Real.sqrt Real.pi) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq zero_lt_one)
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_gaussian 1, div_one]
  have hP_fin : IsFiniteMeasure P := ⟨hP_univ ▸ ENNReal.ofReal_lt_top⟩
  have hP_ne : P ≠ 0 := fun h ↦ by
    have h0 : P Set.univ = 0 := by simp [h]
    rw [hP_univ, ENNReal.ofReal_eq_zero] at h0; linarith [Real.sqrt_pos.mpr Real.pi_pos]
  let ψ : Fin 2 → Fin 2 → ℂ := ![![1, Complex.I], ![2, -Complex.I]]
  let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.diagonal ![(2 : ℂ), 3]
  let q (ξ : ℝ) (x : Fin 2) (t : ℝ) (i : Fin 2) : ℂ :=
    Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * ψ x i
  let C₀ (x₁ x₂ : Fin 2) (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i₁ i₂ ↦ ((Real.sqrt Real.pi * Real.exp (-(1 / 4 : ℝ) * τ ^ 2) : ℝ) : ℂ) *
      (ψ x₁ i₁ * star (ψ x₂ i₂))
  have hψ_ne : ψ ≠ 0 := fun h ↦ by
    have h00 : ψ 0 0 = 0 := by rw [h]; rfl
    simp [ψ] at h00
  have hstat : IsWideSenseStationary P q C₀ := fun x₁ x₂ t τ ↦ by
    ext i₁ i₂; rw [correlationKernel_apply, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun ξ : ℝ ↦ (ENNReal.ofReal (Real.exp (-1 * ξ ^ 2))).toReal •
          (q ξ x₁ (t + τ) i₁ * star (q ξ x₂ t i₂))) = fun ξ : ℝ ↦
        (Complex.exp (Complex.I * (τ : ℂ) * (ξ : ℂ)) * Complex.exp (-(1 : ℂ) * (ξ : ℂ) ^ 2)) *
          (ψ x₁ i₁ * star (ψ x₂ i₂)) from funext fun ξ ↦ by
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp]
        simp only [q, star_mul', Complex.star_def, ← Complex.exp_conj]
        rw [show Complex.exp ((-1 * ξ ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (ξ : ℂ) *
              ((t + τ : ℝ) : ℂ)) * ψ x₁ i₁ * (Complex.exp (conj (Complex.I * (ξ : ℂ) * (t : ℂ))) *
              conj (ψ x₂ i₂))) = (Complex.exp ((-1 * ξ ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ξ : ℂ) * ((t + τ : ℝ) : ℂ)) *
            Complex.exp (conj (Complex.I * (ξ : ℂ) * (t : ℂ)))) * (ψ x₁ i₁ * conj (ψ x₂ i₂)) by
          ring, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 2
        simp [Complex.conj_ofReal]; ring,
      integral_mul_const, fourierIntegral_gaussian (b := 1) (by simp) (τ : ℂ)]
    simp only [C₀, Matrix.of_apply, div_one]; congr 1
    have hpi : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_nonneg]; norm_num
    rw [hpi, Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
  have hC_int : ∀ x₁ x₂ i₁ i₂, Integrable (fun τ ↦ C₀ x₁ x₂ τ i₁ i₂) volume :=
    fun x₁ x₂ i₁ i₂ ↦ by
      rw [show (fun τ : ℝ ↦ C₀ x₁ x₂ τ i₁ i₂) = fun τ : ℝ ↦ (((Real.sqrt Real.pi : ℝ) : ℂ) *
          (ψ x₁ i₁ * star (ψ x₂ i₂))) * ((Real.exp (-(1 / 4 : ℝ) * τ ^ 2) : ℝ) : ℂ) by
        ext τ; simp only [C₀, Matrix.of_apply, Complex.ofReal_mul]; ring]
      exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).ofReal).const_mul _
  have hcsd0 : ∀ x₁ x₂ i₁ i₂, crossSpectralDensity C₀ 0 x₁ x₂ i₁ i₂ =
      ((2 * Real.pi : ℝ) : ℂ) * (ψ x₁ i₁ * star (ψ x₂ i₂)) := fun x₁ x₂ i₁ i₂ ↦ by
    rw [crossSpectralDensity_apply, angularFourier_def,
      show (fun t : ℝ ↦ Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) • C₀ x₁ x₂ t i₁ i₂) =
        fun t : ℝ ↦ Complex.ofRealCLM (Real.exp (-(1 / 4 : ℝ) * t ^ 2)) *
          (((Real.sqrt Real.pi : ℝ) : ℂ) * (ψ x₁ i₁ * star (ψ x₂ i₂))) by
        ext t; simp only [C₀, Matrix.of_apply, Complex.ofReal_zero, mul_zero, zero_mul,
          Complex.exp_zero, one_smul, Complex.ofReal_mul, Complex.ofRealCLM_apply]; ring,
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)),
      integral_gaussian (1 / 4 : ℝ), Complex.ofRealCLM_apply, ← mul_assoc]
    congr 1; rw [← Complex.ofReal_mul]; congr 1
    rw [show Real.pi / (1 / 4 : ℝ) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), mul_assoc, Real.mul_self_sqrt Real.pi_nonneg]
  have hspod : ∀ x₁, correlationIntegralOp Measure.count (crossSpectralDensity C₀ 0) W ψ x₁ =
      ((32 * Real.pi : ℝ) : ℂ) • ψ x₁ := fun x₁ ↦ by
    ext i₁; rw [correlationIntegralOp_apply, integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, Matrix.mulVec,
      dotProduct, hcsd0, Fin.sum_univ_two, W, ψ, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul, Complex.star_def, map_neg, Complex.conj_I, map_ofNat,
      one_ne_zero]
    fin_cases x₁ <;> fin_cases i₁ <;> push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have _ : IsFiniteMeasure (Measure.count : Measure (Fin 2)) := inferInstance
  refine ⟨P, hP_fin, q, C₀, W, ψ, 32 * Real.pi, hP_ne, hψ_ne, by positivity, hstat,
    fun ω x₁ x₂ i₁ i₂ ↦ tendsto_bartlett_crossSpectralDensity _ ω x₁ x₂ i₁ i₂ (hC_int _ _ _ _),
    hspod, (harmonicSpaceTimeMode_eigenmode_iff_spod Measure.count C₀ W 0 ψ
      ((32 * Real.pi : ℝ) : ℂ) hC_int).mpr hspod, ?_⟩
  refine shortTime_tendsto_contPODEnergy W q ψ
    (fun i ↦ (by fun_prop : Continuous fun p : ℝ × Fin 2 × ℝ ↦
      Complex.exp (Complex.I * (p.1 : ℂ) * (p.2.2 : ℂ)) * ψ p.2.1 i).measurable)
    (fun _ _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
    (fun _ _ _ ↦ by dsimp only [q]; fun_prop)
    ⟨3, fun ξ x t _ i j ↦ ⟨by fin_cases i <;> fin_cases j <;> simp [W]; norm_num,
      by fin_cases x <;> fin_cases i <;> simp [ψ]; norm_num, ?_⟩⟩
  rw [norm_mul, Complex.norm_exp, show (Complex.I * (ξ : ℂ) * (t : ℂ)).re = 0 by simp,
    Real.exp_zero, one_mul]; fin_cases x <;> fin_cases i <;> simp [ψ]; norm_num
end JointNonVacuity

end Papers.arxiv_2206_08995
end

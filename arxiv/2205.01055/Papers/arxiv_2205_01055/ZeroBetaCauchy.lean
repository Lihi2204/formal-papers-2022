module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2205_01055.Defs
public import Papers.arxiv_2205_01055.ZeroBetaAnalyticCauchy

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Section 1 Local Cauchy Problem for $\beta = 0$: Compact-Fourier Disproofs and Analytic Bridges

Formalizes the Section 1 local-in-time Cauchy problem for $\partial_t^2 u = \alpha (\partial_x u)^2$
(`main.tex`, lines 266–275), formulating compact
Fourier support directly on Mathlib's `MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ` with no bespoke
Fourier carriers. Disproves preservation of compact Fourier support on `Real.sinc (R * x)` and
against `IsCosmologicalWaveSolBefore`, and bridges compactly Fourier-supported initial data to
`Papers.arxiv_2205_01055.ZeroBetaAnalyticCauchy`.

## Main declarations

- **Scaled sinc counterexample and $L^2$ disproof**:
  `Papers.arxiv_2205_01055.compactFourier_sinc_scaled`,
  `Papers.arxiv_2205_01055.not_compactFourier_deriv_sinc_sq`,
  `Papers.arxiv_2205_01055.zero_beta_duhamel_escapes_compactFourier`,
  `Papers.arxiv_2205_01055.memLp_deriv_scaled_sinc_sq`,
  `Papers.arxiv_2205_01055.no_compactFourier_L2_sol_of_sinc`.
- **Classical PDE disproofs against `IsCosmologicalWaveSolBefore`**:
  `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_L2_diff_sq_le`,
  `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_memLp_four`.
- **Analytic Fourier–Wiener bridges**:
  `Papers.arxiv_2205_01055.exists_hermitianL1_of_compactFourier`,
  `Papers.arxiv_2205_01055.exists_analytic_zero_beta_cauchy_sol_of_compactFourier`,
  `Papers.arxiv_2205_01055.exists_analytic_zero_beta_sol_of_sinc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set intervalIntegral
open scoped ContDiff FourierTransform Topology

/-! ### Part 1: Private Fourier Helpers on `MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ` -/

section FourierSupportHelpers

private lemma ae_neg_iff {p : ℝ → Prop} :
    (∀ᵐ ξ ∂(volume : Measure ℝ), p (-ξ)) ↔ ∀ᵐ ξ ∂(volume : Measure ℝ), p ξ := by
  constructor
  · intro h
    have h' := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
    exact h'.mono fun ξ hξ ↦ by simpa using hξ
  · exact fun h ↦ (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h

private lemma isClosed_compactFourierSubspace (σ : ℝ) :
    IsClosed {u : Lp (α := ℝ) ℂ 2 volume |
      ∀ᵐ ξ ∂volume, σ < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ u : ℝ → ℂ) ξ = 0} := by
  refine IsSeqClosed.isClosed fun u g hu hlim ↦ ?_
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.continuousAt.tendsto.comp hlim)).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr fun k ↦ hu (ns k)] with ξ hξ_lim hξ_zero hlt
  exact (tendsto_const_nhds_iff.mp (hξ_lim.congr fun k ↦ hξ_zero k hlt)).symm

private lemma fourier_vanish_sub {σ : ℝ} {u v : Lp (α := ℝ) ℂ 2 volume}
    (hu : ∀ᵐ ξ ∂volume, σ < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ u : ℝ → ℂ) ξ = 0)
    (hv : ∀ᵐ ξ ∂volume, σ < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ v : ℝ → ℂ) ξ = 0) :
    ∀ᵐ ξ ∂volume, σ < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ (u - v) : ℝ → ℂ) ξ = 0 := by
  rw [map_sub]
  filter_upwards [hu, hv, Lp.coeFn_sub (Lp.fourierTransformₗᵢ ℝ ℂ u)
    (Lp.fourierTransformₗᵢ ℝ ℂ v)] with ξ h1 h2 h3 hlt
  rw [h3, Pi.sub_apply, h1 hlt, h2 hlt, sub_zero]

private lemma fourier_vanish_smul {σ : ℝ} (c : ℂ) {u : Lp (α := ℝ) ℂ 2 volume}
    (hu : ∀ᵐ ξ ∂volume, σ < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ u : ℝ → ℂ) ξ = 0) :
    ∀ᵐ ξ ∂volume, σ < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ (c • u) : ℝ → ℂ) ξ = 0 := by
  rw [map_smul]
  filter_upwards [hu, Lp.coeFn_smul c (Lp.fourierTransformₗᵢ ℝ ℂ u)] with ξ h1 h2 hlt
  rw [h2, Pi.smul_apply, h1 hlt, smul_zero]

private lemma memLp_two_real_of_fourierSupport {σ : ℝ} {f : ℝ → ℝ}
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    MemLp f 2 volume := by
  rcases hf with ⟨fHat, _, hae⟩
  have hmc : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume :=
    (Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)).ae_eq hae.symm
  simpa [Function.comp_def] using Complex.reCLM.comp_memLp' hmc

private lemma fourierSupport_mono {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) {f : ℝ → ℝ}
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ₁ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ₂ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat) :=
  let ⟨fHat, hvan, hae⟩ := hf
  ⟨fHat, hvan.mono fun _ h hlt ↦ h (lt_of_le_of_lt hσ hlt), hae⟩

private lemma fourierSupport_of_ae_eq {σ : ℝ} {f g : ℝ → ℝ}
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat))
    (hfg : f =ᵐ[volume] g) :
    ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (g x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat) :=
  let ⟨fHat, hvan, hae⟩ := hf
  ⟨fHat, hvan, (hfg.and hae).mono fun _ ⟨h1, h2⟩ ↦ (congrArg Complex.ofReal h1.symm).trans h2⟩

private lemma fourierSupport_sub {σ : ℝ} {f g : ℝ → ℝ}
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat))
    (hg : ∃ gHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (gHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (g x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm gHat)) :
    ∃ hHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (hHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ ((f x - g x : ℝ) : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm hHat) := by
  rcases hf with ⟨u, hu, hfu⟩; rcases hg with ⟨v, hv, hgv⟩
  refine ⟨u - v, (hu.and (hv.and (Lp.coeFn_sub u v))).mono fun ξ ⟨h1, h2, h3⟩ hlt ↦ ?_,
    (map_sub (Lp.fourierTransformₗᵢ ℝ ℂ).symm u v).symm ▸ (hfu.and (hgv.and (Lp.coeFn_sub
      ((Lp.fourierTransformₗᵢ ℝ ℂ).symm u) ((Lp.fourierTransformₗᵢ ℝ ℂ).symm v)))).mono
        fun x ⟨h1, h2, h3⟩ ↦ ?_⟩
  · rw [h3, Pi.sub_apply, h1 hlt, h2 hlt, sub_zero]
  · rw [h3, Pi.sub_apply, ← h1, ← h2, ← Complex.ofReal_sub]

private lemma fourierSupport_smul {σ : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    ∃ hHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (hHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ ((c * f x : ℝ) : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm hHat) := by
  rcases hf with ⟨u, hu, hfu⟩
  refine ⟨(c : ℂ) • u, (hu.and (Lp.coeFn_smul (c : ℂ) u)).mono fun ξ ⟨h1, h2⟩ hlt ↦ by
      rw [h2, Pi.smul_apply, h1 hlt, smul_zero],
    (map_smul (Lp.fourierTransformₗᵢ ℝ ℂ).symm (c : ℂ) u).symm ▸ (hfu.and (Lp.coeFn_smul (c : ℂ)
      ((Lp.fourierTransformₗᵢ ℝ ℂ).symm u))).mono fun x ⟨h1, h2⟩ ↦ by
        rw [h2, Pi.smul_apply, smul_eq_mul, ← h1, ← Complex.ofReal_mul]⟩

/-- On `L¹ ∩ L²`, the inverse Fourier transform on `L²` coincides a.e. with the Fourier
inversion integral `𝓕⁻ h`. -/
private lemma coeFn_fourierInv_toLp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {h : E → F} (hh : Integrable h) (hh₂ : MemLp h 2) :
    ⇑((Lp.fourierTransformₗᵢ E F).symm (hh₂.toLp h) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      𝓕⁻ h := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hh.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  change (Lp.toTemperedDistribution (𝓕⁻ (hh₂.toLp h))) φ = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hh hh₂.coeFn_toLp φ

end FourierSupportHelpers

/-! ### Part 2: Direct Fourier Proof for `Real.sinc (R * x)` and
`(deriv (fun y ↦ Real.sinc (R * y))) ^ 2` -/

private lemma memLp_two_of_bdd {f : ℝ → ℂ} (hf : Integrable f volume) {C : ℝ}
    (hbd : ∀ ξ : ℝ, ‖f ξ‖ ≤ C) : MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    ((hf.norm.const_mul (max C 0)).mono' (hf.aestronglyMeasurable.norm.pow 2)
      (.of_forall fun ξ ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right ((hbd ξ).trans (le_max_left _ _)) (norm_nonneg _)

private lemma integrable_indicator_Icc_const {E : Type*} [NormedAddCommGroup E] (a b : ℝ) (c : E) :
    Integrable ((Icc a b).indicator fun _ ↦ c) volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma integral_indicator_Icc_const {a b c : ℝ} (hab : a ≤ b) :
    ∫ x : ℝ, (Icc a b).indicator (fun _ ↦ c) x = (b - a) * c := by
  rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]

private lemma integrable_sq_of_memLp_real {f : ℝ → ℝ}
    (hf : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume) : Integrable (fun x : ℝ ↦ (f x) ^ 2) volume :=
  ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).congr
    (.of_forall fun x ↦ by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])

private lemma hasDerivAt_fourierInv_of_integrable {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hg : Integrable (fun ξ : ℝ ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ : ℂ) * φ ξ) volume)
    (x : ℝ) :
    HasDerivAt (𝓕⁻ φ)
      (𝓕⁻ (fun ξ : ℝ ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ : ℂ) * φ ξ) x) x := by
  let g : ℝ → ℂ := fun ξ ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ : ℂ) * φ ξ
  let F : ℝ → ℝ → ℂ := fun y ξ ↦
    Complex.exp (((2 * Real.pi * (ξ * y) : ℝ) : ℂ) * Complex.I) * φ ξ
  let F' : ℝ → ℝ → ℂ := fun y ξ ↦
    Complex.exp (((2 * Real.pi * (ξ * y) : ℝ) : ℂ) * Complex.I) * g ξ
  have hexp : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (((2 * Real.pi * (p.2 * p.1) : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_snd.mul continuous_fst))).mul continuous_const)
  have hint_F : ∀ y : ℝ, Integrable (F y) volume := fun y ↦
    hφ.norm.mono' ((hexp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable) (.of_forall fun ξ ↦ by
        dsimp only [F]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    Filter.univ_mem (.of_forall fun y ↦ (hint_F y).aestronglyMeasurable) (hint_F x)
    ((hexp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (.of_forall fun ξ y _ ↦ by
      dsimp only [F']; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]) hg.norm
    (.of_forall fun ξ y _ ↦ by
      have hin : HasDerivAt (fun r : ℝ ↦ ((2 * Real.pi * (ξ * r) : ℝ) : ℂ) * Complex.I)
          ((2 * Real.pi : ℂ) * Complex.I * (ξ : ℂ)) y := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (((hasDerivAt_id y).const_mul ξ).const_mul (2 * Real.pi)).ofReal_comp.mul_const
            Complex.I
      simpa [F, F', g, mul_assoc] using hin.cexp.mul_const (φ ξ))).2
  rwa [show (fun y : ℝ ↦ ∫ ξ : ℝ, F y ξ) = 𝓕⁻ φ from funext fun y ↦ by
      rw [Real.fourierInv_eq']; simp [F, RCLike.inner_apply, smul_eq_mul, conj_trivial, mul_comm y],
    show ∫ ξ : ℝ, F' x ξ = 𝓕⁻ g x from by
      rw [Real.fourierInv_eq']; simp [F', RCLike.inner_apply, smul_eq_mul, conj_trivial,
        mul_comm x]] at hd

section SincCounterexample

private def sincSpec (R : ℝ) : ℝ → ℂ :=
  (Icc (-(R / (2 * Real.pi))) (R / (2 * Real.pi))).indicator fun _ ↦ (Real.pi / R : ℂ)

private def sincDerivSpec (R : ℝ) : ℝ → ℂ :=
  fun ξ ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ : ℂ) * sincSpec R ξ

private def sincDerivSqSpec (R : ℝ) : ℝ → ℂ :=
  MeasureTheory.convolution (sincDerivSpec R) (sincDerivSpec R)
    (ContinuousLinearMap.mul ℝ ℂ) volume

private lemma integrable_sincSpec (R : ℝ) : Integrable (sincSpec R) volume :=
  integrable_indicator_Icc_const _ _ _

private lemma memLp_two_sincSpec {R : ℝ} (hR : 0 < R) : MemLp (sincSpec R) 2 volume :=
  memLp_two_of_bdd (integrable_sincSpec R) (C := Real.pi / R) fun ξ ↦ by
    by_cases hξ : ξ ∈ Icc (-(R / (2 * Real.pi))) (R / (2 * Real.pi))
    · simp [sincSpec, hξ, abs_of_pos Real.pi_pos, abs_of_pos hR]
    · simp only [sincSpec, indicator_of_notMem hξ, norm_zero]; positivity

private lemma fourierInv_sincSpec {R : ℝ} (hR : 0 < R) (x : ℝ) :
    𝓕⁻ (sincSpec R) x = (Real.sinc (R * x) : ℂ) := by
  let a : ℝ := R / (2 * Real.pi)
  have hsin_zero : ∫ u in (-1 : ℝ)..1, Real.sin (u * (R * x)) = 0 := by
    have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun u ↦ Real.sin (u * (R * x)))
    simp only [neg_neg, neg_mul, Real.sin_neg, intervalIntegral.integral_neg] at hc; linarith
  rw [Real.fourierInv_eq', show (fun ξ : ℝ ↦
      Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) • sincSpec R ξ) =
      (Icc (-a) a).indicator (fun ξ ↦
        Complex.exp (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * (Real.pi / R : ℂ)) from
      funext fun ξ ↦ by by_cases h : ξ ∈ Icc (-a) a <;> simp [sincSpec, a, h, mul_comm x ξ],
    MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by
      have ha : 0 ≤ a := by dsimp [a]; positivity
      linarith)]
  have hcomp := intervalIntegral.smul_integral_comp_mul_left (a := (-1 : ℝ)) (b := 1) (c := a)
    (f := fun ξ : ℝ ↦
      Complex.exp (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * (Real.pi / R : ℂ))
  simp only [mul_neg, mul_one, Complex.real_smul] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  have harg : (fun u : ℝ ↦ (a : ℂ) *
      (Complex.exp (((2 * Real.pi * ((a * u) * x) : ℝ) : ℂ) * Complex.I) * (Real.pi / R : ℂ))) =
      fun u : ℝ ↦ (2 : ℂ)⁻¹ *
        ((Real.cos (u * (R * x)) : ℂ) + Complex.I * (Real.sin (u * (R * x)) : ℂ)) := by
    ext u
    have ha1 : (a : ℂ) * (Real.pi / R : ℂ) = (2 : ℂ)⁻¹ := by
      dsimp only [a]; push_cast; field_simp [hR.ne', Real.pi_ne_zero]
    have ha2 : 2 * Real.pi * ((a * u) * x) = u * (R * x) := by
      dsimp only [a]; field_simp [Real.pi_ne_zero]
    rw [ha2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← ha1]; ring
  have hmul : Continuous (fun u : ℝ ↦ u * (R * x)) := continuous_id.mul continuous_const
  have hc_cos : IntervalIntegrable (fun u : ℝ ↦ (Real.cos (u * (R * x)) : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hmul)).intervalIntegrable (-1) 1
  have hc_sin :
      IntervalIntegrable (fun u : ℝ ↦ Complex.I * (Real.sin (u * (R * x)) : ℂ)) volume (-1) 1 :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (Real.continuous_sin.comp hmul))).intervalIntegrable (-1) 1
  rw [harg, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc_cos hc_sin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hsin_zero, Complex.ofReal_zero, mul_zero, add_zero,
    show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
    ← Real.sinc_eq_half_integral_cos]

/-- For every `R > 0`, `x ↦ Real.sinc (R * x)` has `L²` Fourier transform supported in
`[-R / (2 * π), R / (2 * π)]`. -/
theorem compactFourier_sinc_scaled {R : ℝ} (hR : 0 < R) :
    ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, R / (2 * Real.pi) < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (Real.sinc (R * x) : ℂ)) =ᵐ[volume]
        ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat) := by
  have hmem2 := memLp_two_sincSpec hR
  refine ⟨hmem2.toLp (sincSpec R), hmem2.coeFn_toLp.mono fun ξ hξ hlt ↦ ?_,
    (coeFn_fourierInv_toLp (integrable_sincSpec R) hmem2).mono fun x hx ↦
      (fourierInv_sincSpec hR x).symm.trans hx.symm⟩
  rw [hξ, sincSpec, indicator_of_notMem (by
    rw [mem_Icc, not_and_or, not_le, not_le]
    exact (lt_abs.mp hlt).elim Or.inr fun h ↦ Or.inl (by linarith))]

private lemma norm_sincDerivSpec (R ξ : ℝ) :
    ‖sincDerivSpec R ξ‖ = 2 * Real.pi * |ξ| * ‖sincSpec R ξ‖ := by
  simp [sincDerivSpec, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]

private lemma integrable_sincDerivSpec (R : ℝ) : Integrable (sincDerivSpec R) volume := by
  let a : ℝ := R / (2 * Real.pi)
  refine ((integrable_sincSpec R).norm.const_mul (2 * Real.pi * |a|)).mono'
    ((measurable_const.mul Complex.continuous_ofReal.measurable).mul
      (measurable_const.indicator measurableSet_Icc)).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [norm_sincDerivSpec]
  by_cases hξ : ξ ∈ Icc (-a) a
  · have hξ_abs : |ξ| ≤ |a| := abs_le.mpr
      ⟨(neg_le_neg (le_abs_self a)).trans hξ.1, hξ.2.trans (le_abs_self a)⟩
    calc 2 * Real.pi * |ξ| * ‖sincSpec R ξ‖ ≤ 2 * Real.pi * |a| * ‖sincSpec R ξ‖ := by gcongr
      _ = _ := by ring
  · simp [sincSpec, a, indicator_of_notMem hξ]

private lemma norm_sincDerivSpec_le {R : ℝ} (hR : 0 < R) (ξ : ℝ) :
    ‖sincDerivSpec R ξ‖ ≤ Real.pi := by
  let a : ℝ := R / (2 * Real.pi)
  rw [norm_sincDerivSpec]
  by_cases hξ : ξ ∈ Icc (-a) a
  · have hξ_abs : |ξ| ≤ a := abs_le.mpr hξ
    rw [show ‖sincSpec R ξ‖ = Real.pi / R by
      simp [sincSpec, a, indicator_of_mem hξ, abs_of_pos Real.pi_pos, abs_of_pos hR]]
    calc 2 * Real.pi * |ξ| * (Real.pi / R) ≤ 2 * Real.pi * a * (Real.pi / R) := by gcongr
      _ = Real.pi := by dsimp [a]; field_simp [hR.ne', Real.pi_ne_zero]
  · simp [sincSpec, a, indicator_of_notMem hξ, Real.pi_pos.le]

private lemma fourierInv_sincDerivSpec {R : ℝ} (hR : 0 < R) (x : ℝ) :
    𝓕⁻ (sincDerivSpec R) x = ((deriv (fun y ↦ Real.sinc (R * y)) x : ℝ) : ℂ) := by
  have hderiv := hasDerivAt_fourierInv_of_integrable (integrable_sincSpec R)
    (integrable_sincDerivSpec R) x
  rw [show 𝓕⁻ (sincSpec R) = fun y : ℝ ↦ (Real.sinc (R * y) : ℂ) from
    funext (fourierInv_sincSpec hR)] at hderiv
  exact hderiv.unique (((Real.contDiff_sinc.comp
    (contDiff_const.mul contDiff_id)).differentiable (by simp) x).hasDerivAt.ofReal_comp)

private lemma integrable_sincDerivSqSpec (R : ℝ) : Integrable (sincDerivSqSpec R) volume :=
  (integrable_sincDerivSpec R).integrable_convolution
    (ContinuousLinearMap.mul ℝ ℂ) (integrable_sincDerivSpec R)

private lemma memLp_two_sincDerivSqSpec {R : ℝ} (hR : 0 < R) :
    MemLp (sincDerivSqSpec R) 2 volume := by
  refine memLp_two_of_bdd (integrable_sincDerivSqSpec R)
    (C := (∫ η : ℝ, ‖sincDerivSpec R η‖) * Real.pi) fun ξ ↦ ?_
  have hpt : ∀ η : ℝ,
      ‖(ContinuousLinearMap.mul ℝ ℂ) (sincDerivSpec R η) (sincDerivSpec R (ξ - η))‖ ≤
        ‖sincDerivSpec R η‖ * Real.pi := fun η ↦ by
    rw [ContinuousLinearMap.mul_apply', norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_sincDerivSpec_le hR (ξ - η)) (norm_nonneg _)
  rw [sincDerivSqSpec, convolution_def]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ((integral_mono
    ((integrable_sincDerivSpec R).norm.mul_const Real.pi |>.mono'
      ((integrable_sincDerivSpec R).aestronglyMeasurable.convolution_integrand_snd
        (ContinuousLinearMap.mul ℝ ℂ) (integrable_sincDerivSpec R).aestronglyMeasurable ξ).norm
      (.of_forall fun η ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hpt η))
    ((integrable_sincDerivSpec R).norm.mul_const Real.pi) hpt).trans_eq
      (MeasureTheory.integral_mul_const _ _))

private lemma fourierInv_sincDerivSqSpec {R : ℝ} (hR : 0 < R) (x : ℝ) :
    𝓕⁻ (sincDerivSqSpec R) x = (((deriv (fun y ↦ Real.sinc (R * y)) x) ^ 2 : ℝ) : ℂ) := by
  have hconv : sincDerivSqSpec R = MeasureTheory.convolution (sincDerivSpec R) (sincDerivSpec R)
      (ContinuousLinearMap.mul ℂ ℂ) volume := rfl
  rw [Real.fourierInv_eq_fourier_neg, hconv,
    Real.fourier_mul_convolution_eq (integrable_sincDerivSpec R) (integrable_sincDerivSpec R),
    ← Real.fourierInv_eq_fourier_neg, fourierInv_sincDerivSpec hR x, ← sq, ← Complex.ofReal_pow]

private lemma sincDerivSqSpec_re_neg {R ξ : ℝ} (hR : 0 < R)
    (hξ : ξ ∈ Ioo (R / (2 * Real.pi)) (R / Real.pi)) : (sincDerivSqSpec R ξ).re < 0 := by
  let a : ℝ := R / (2 * Real.pi)
  have ha : 0 < a := by dsimp [a]; positivity
  have hξ_2a : ξ < 2 * a := (show R / Real.pi = 2 * a by dsimp [a]; ring) ▸ hξ.2
  have hcon : ConvolutionExistsAt (sincDerivSpec R) (sincDerivSpec R) ξ
      (ContinuousLinearMap.mul ℝ ℂ) volume :=
    ((integrable_sincDerivSpec R).norm.mul_const Real.pi).mono'
      ((integrable_sincDerivSpec R).aestronglyMeasurable.convolution_integrand_snd
        (ContinuousLinearMap.mul ℝ ℂ) (integrable_sincDerivSpec R).aestronglyMeasurable ξ)
      (.of_forall fun η ↦ by
        rw [ContinuousLinearMap.mul_apply', norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sincDerivSpec_le hR (ξ - η)) (norm_nonneg _))
  have hre_int : (sincDerivSqSpec R ξ).re =
      ∫ η : ℝ, (sincDerivSpec R η * sincDerivSpec R (ξ - η)).re := by
    rw [sincDerivSqSpec, convolution_def]
    simpa [ContinuousLinearMap.mul_apply'] using
      (Complex.reCLM.integral_comp_comm hcon.integrable).symm
  have hξa : 0 < ξ - a := sub_pos.mpr hξ.1
  let c₀ : ℝ := (2 * Real.pi * (Real.pi / R)) ^ 2 * (ξ - a) ^ 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hneg_le : ∀ η : ℝ, (Icc (ξ - a) a).indicator (fun _ ↦ c₀) η ≤
      -(sincDerivSpec R η * sincDerivSpec R (ξ - η)).re := fun η ↦ by
    by_cases hη : η ∈ Icc (ξ - a) a
    · have hη1 : η ∈ Icc (-a) a := ⟨by linarith [hη.1, hξ.1, ha], hη.2⟩
      have hη2 : ξ - η ∈ Icc (-a) a := ⟨by linarith [hη.2, hξ.1, ha], by linarith [hη.1]⟩
      have hprod : sincDerivSpec R η * sincDerivSpec R (ξ - η) =
          ((-((2 * Real.pi * (Real.pi / R)) ^ 2 * (η * (ξ - η))) : ℝ) : ℂ) := by
        simp only [sincDerivSpec, sincSpec, a, indicator_of_mem hη1, indicator_of_mem hη2]
        push_cast; have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination ((2 * (Real.pi : ℂ) * ((Real.pi : ℂ) / (R : ℂ))) ^ 2 *
          ((η : ℂ) * ((ξ : ℂ) - (η : ℂ)))) * hI
      rw [indicator_of_mem hη, hprod, Complex.ofReal_re, neg_neg]
      have hge : (ξ - a) ^ 2 ≤ η * (ξ - η) := by
        rw [sq]
        exact mul_le_mul hη.1 (by linarith [hη.2]) (by linarith [hξa]) (by linarith [hη.1, hξa])
      exact mul_le_mul_of_nonneg_left hge (sq_nonneg _)
    · have hη' := hη; rw [mem_Icc, not_and_or, not_le, not_le] at hη'
      have hzero : sincDerivSpec R η * sincDerivSpec R (ξ - η) = 0 := hη'.elim
        (fun _ ↦ by simp [sincDerivSpec, sincSpec, a,
          indicator_of_notMem (fun hm ↦ by linarith [hm.2] : ξ - η ∉ Icc (-a) a)])
        (fun _ ↦ by simp [sincDerivSpec, sincSpec, a,
          indicator_of_notMem (fun hm ↦ by linarith [hm.2] : η ∉ Icc (-a) a)])
      rw [indicator_of_notMem hη, hzero, Complex.zero_re, neg_zero]
  have hneg_int : Integrable (fun η : ℝ ↦ -(sincDerivSpec R η * sincDerivSpec R (ξ - η)).re)
      volume :=
    ((Complex.reCLM.integrable_comp hcon.integrable).neg).congr (.of_forall fun _ ↦ rfl)
  have hmono := integral_mono (integrable_indicator_Icc_const _ _ _) hneg_int hneg_le
  rw [integral_indicator_Icc_const (by linarith [hξ_2a]), MeasureTheory.integral_neg,
    ← hre_int] at hmono
  linarith [mul_pos (by linarith [hξ_2a] : 0 < a - (ξ - a)) hc₀]

/-- For every `R > 0` and every `σ < R / Real.pi`, `(deriv (fun y ↦ Real.sinc (R * y)) ·) ^ 2`
does not have `L²` Fourier transform supported in `[-σ, σ]`. -/
theorem not_compactFourier_deriv_sinc_sq {R σ : ℝ} (hR : 0 < R) (hσ : σ < R / Real.pi) :
    ¬ ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (((deriv (fun y ↦ Real.sinc (R * y)) x) ^ 2 : ℝ) : ℂ)) =ᵐ[volume]
        ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat) := by
  rintro ⟨fHat, hvan, hae⟩
  have hΨ_mem2 := memLp_two_sincDerivSqSpec hR
  have heq_hat : fHat = hΨ_mem2.toLp (sincDerivSqSpec R) := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).symm.injective; apply Lp.ext
    filter_upwards [hae, coeFn_fourierInv_toLp (integrable_sincDerivSqSpec R) hΨ_mem2]
      with x h1 h2
    rw [← h1, h2, fourierInv_sincDerivSqSpec hR x]
  have hΨ_van : ∀ᵐ ξ ∂volume, σ < |ξ| → sincDerivSqSpec R ξ = 0 :=
    (hvan.and hΨ_mem2.coeFn_toLp).mono fun ξ ⟨h1, h2⟩ hlt ↦ (h2 ▸ heq_hat ▸ h1) hlt
  have hs_ne : (Ioo (max σ (R / (2 * Real.pi))) (R / Real.pi)).Nonempty :=
    nonempty_Ioo.mpr (max_lt hσ (by
      rw [div_lt_div_iff_of_pos_left hR (by positivity) Real.pi_pos]; linarith [Real.pi_pos]))
  have hs_ae : ∃ ξ ∈ Ioo (max σ (R / (2 * Real.pi))) (R / Real.pi),
      σ < |ξ| → sincDerivSqSpec R ξ = 0 := by
    by_contra hnone; push Not at hnone
    exact (isOpen_Ioo.measure_pos volume hs_ne).ne'
      (measure_mono_null (fun ξ hξ ↦ not_imp.mpr (hnone ξ hξ)) (ae_iff.mp hΨ_van))
  obtain ⟨ξ, hξs, hξ0⟩ := hs_ae
  have hξ_Ioo : ξ ∈ Ioo (R / (2 * Real.pi)) (R / Real.pi) :=
    ⟨(le_max_right _ _).trans_lt hξs.1, hξs.2⟩
  have hneg := sincDerivSqSpec_re_neg hR hξ_Ioo
  rw [hξ0 ((abs_of_pos (lt_trans (by positivity) hξ_Ioo.1)).symm ▸
    (le_max_left _ _).trans_lt hξs.1), Complex.zero_re] at hneg
  exact lt_irrefl 0 hneg

/-- **Disproof of compact-Fourier-support preservation for
$\partial_t^2 u = \alpha (\partial_x u)^2$**:
for every `R > 0`, `α ≠ 0`, `t ≠ 0`, and `σ < R / Real.pi`, the initial datum
`f x := Real.sinc (R * x)` has `L²` Fourier transform supported in
`[-R / (2 * π), R / (2 * π)]`, yet the first Duhamel iterate
`x ↦ f x + (α / 2) * t ^ 2 * (deriv f x) ^ 2` does not have Fourier support in `[-σ, σ]`. -/
theorem zero_beta_duhamel_escapes_compactFourier {R α t σ : ℝ} (hR : 0 < R) (hα : α ≠ 0)
    (ht : t ≠ 0) (hσ : σ < R / Real.pi) :
    (∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, R / (2 * Real.pi) < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (Real.sinc (R * x) : ℂ)) =ᵐ[volume]
        ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) ∧
      ¬ ∃ gHat : Lp (α := ℝ) ℂ 2 volume,
        (∀ᵐ ξ ∂volume, σ < |ξ| → (gHat : ℝ → ℂ) ξ = 0) ∧
        (fun x : ℝ ↦ ((Real.sinc (R * x) + (α / 2) * t ^ 2 *
          (deriv (fun y ↦ Real.sinc (R * y)) x) ^ 2 : ℝ) : ℂ)) =ᵐ[volume]
          ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm gHat) := by
  refine ⟨compactFourier_sinc_scaled hR, fun hdu ↦ ?_⟩
  have hσ' : max σ (R / (2 * Real.pi)) < R / Real.pi := max_lt hσ
    (by rw [div_lt_div_iff_of_pos_left hR (by positivity) Real.pi_pos]; linarith [Real.pi_pos])
  have hsub := fourierSupport_of_ae_eq
    (fourierSupport_sub (fourierSupport_mono (le_max_left _ _) hdu)
      (fourierSupport_mono (le_max_right _ _) (compactFourier_sinc_scaled hR)))
    (.of_forall fun x ↦ add_sub_cancel_left _ _)
  exact not_compactFourier_deriv_sinc_sq hR hσ' <|
    fourierSupport_of_ae_eq (fourierSupport_smul (((α / 2) * t ^ 2)⁻¹) hsub)
      (.of_forall fun x ↦ by field_simp [hα, ht])

/-- For every `R > 0`, `x ↦ (((deriv (fun y ↦ Real.sinc (R * y)) x) ^ 2 : ℝ) : ℂ)` is
square-integrable on `ℝ`. -/
theorem memLp_deriv_scaled_sinc_sq (R : ℝ) (hR : 0 < R) :
    MemLp (fun x : ℝ ↦ (((deriv (fun y ↦ Real.sinc (R * y)) x) ^ 2 : ℝ) : ℂ)) 2 volume :=
  (Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm ((memLp_two_sincDerivSqSpec hR).toLp _))).ae_eq
    ((coeFn_fourierInv_toLp (integrable_sincDerivSqSpec R)
      (memLp_two_sincDerivSqSpec hR)).mono fun x hx ↦ hx.trans (fourierInv_sincDerivSqSpec hR x))

/-- **No `L²`-compact-Fourier-support Cauchy curve solves $\partial_t^2 u = \alpha (\partial_x u)^2$
from $u(0, x) = \mathrm{sinc}(Rx)$ and $\partial_t u(0, x) = 0$**: for every `R > 0`,
`σ < R / Real.pi`, `T > 0`, and `α ≠ 0`, there is no curve `u : ℝ → Lp ℂ 2 volume` whose `L²`
Fourier transform vanishes a.e. outside `[-σ, σ]` on `[0, T)` and whose second-order difference
quotient `(2 / t ^ 2) • (u t - u 0)` at `0⁺` converges in `L²` to
`α • (deriv (fun y ↦ Real.sinc (R * y)) ·) ^ 2`. -/
theorem no_compactFourier_L2_sol_of_sinc {R σ T α : ℝ} (hR : 0 < R) (hσ : σ < R / Real.pi)
    (hT : 0 < T) (hα : α ≠ 0) :
    ¬ ∃ u : ℝ → Lp (α := ℝ) ℂ 2 volume,
      (∀ t ∈ Ico 0 T, ∀ᵐ ξ ∂volume, σ < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ (u t) : ℝ → ℂ) ξ = 0) ∧
      ((u 0 : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.sinc (R * x) : ℂ)) ∧
      Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (u t - u 0)) (𝓝[>] 0)
        (𝓝 (α • (memLp_deriv_scaled_sinc_sq R hR).toLp _)) := by
  rintro ⟨u, hu_mem, _, hu_lim⟩
  have hmem_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (2 / t ^ 2) • (u t - u 0) ∈ {v : Lp (α := ℝ) ℂ 2 volume |
        ∀ᵐ ξ ∂volume, σ < |ξ| → (Lp.fourierTransformₗᵢ ℝ ℂ v : ℝ → ℂ) ξ = 0} := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have hsmul := fourier_vanish_smul ((2 / t ^ 2 : ℝ) : ℂ)
      (fourier_vanish_sub (hu_mem t ⟨ht.1.le, ht.2⟩) (hu_mem 0 ⟨le_rfl, hT⟩))
    rwa [Complex.coe_smul] at hsmul
  have hlim_smul : ∀ᵐ ξ ∂volume, σ < |ξ| →
      (Lp.fourierTransformₗᵢ ℝ ℂ (α • (memLp_deriv_scaled_sinc_sq R hR).toLp _) : ℝ → ℂ) ξ = 0 :=
    (isClosed_compactFourierSubspace σ).mem_of_tendsto hu_lim hmem_ev
  have hlim_mem : ∀ᵐ ξ ∂volume, σ < |ξ| →
      (Lp.fourierTransformₗᵢ ℝ ℂ ((memLp_deriv_scaled_sinc_sq R hR).toLp _) : ℝ → ℂ) ξ = 0 := by
    let z := (memLp_deriv_scaled_sinc_sq R hR).toLp _
    have hinv := fourier_vanish_smul ((α⁻¹ : ℝ) : ℂ) hlim_smul
    have h_eq : ((α⁻¹ : ℝ) : ℂ) • (α • z) = z := Lp.ext <| by
      filter_upwards [Lp.coeFn_smul ((α⁻¹ : ℝ) : ℂ) (α • z), Lp.coeFn_smul α z] with x h1 h2
      rw [h1]; dsimp only [Pi.smul_apply]; rw [h2]; dsimp only [Pi.smul_apply]
      rw [Complex.coe_smul, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hα, one_smul]
    rwa [h_eq] at hinv
  refine not_compactFourier_deriv_sinc_sq hR hσ
    ⟨Lp.fourierTransformₗᵢ ℝ ℂ ((memLp_deriv_scaled_sinc_sq R hR).toLp _), hlim_mem, ?_⟩
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply]
  exact (memLp_deriv_scaled_sinc_sq R hR).coeFn_toLp.symm

end SincCounterexample

/-! ### Part 3: Direct Classical PDE Disproofs against `IsCosmologicalWaveSolBefore` -/

section ClassicalPDEDisproofs

private lemma integrable_inner_of_memLp {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x : ℝ ↦ inner ℂ (f x) (g x)) volume :=
  (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf |>.add
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)).const_mul
      (1 / 2 : ℝ)).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (.of_forall fun x ↦ (norm_inner_le_norm (𝕜 := ℂ) (f x) (g x)).trans <| by
      simpa [Pi.add_apply] using (by nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)] :
        ‖f x‖ * ‖g x‖ ≤ (1 / 2 : ℝ) * (‖f x‖ ^ 2 + ‖g x‖ ^ 2)))

private lemma intervalIntegral_double_eq_mul_sub_on {h : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hh : ContinuousOn h (Icc 0 t)) :
    ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, h s = ∫ s in (0 : ℝ)..t, (t - s) * h s := by
  let hE : ℝ → ℝ := fun s ↦ h (max 0 (min s t))
  have hcE : Continuous hE :=
    hh.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) fun _ ↦
      ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  have hc : Continuous (fun τ ↦ ∫ s in (0 : ℝ)..τ, hE s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (f := fun _ s ↦ hE s) (hcE.comp continuous_snd) continuous_id
  have hD : ∀ u : ℝ, HasDerivAt (fun r ↦ (∫ τ in (0 : ℝ)..r, ∫ s in (0 : ℝ)..τ, hE s) -
      (r * (∫ s in (0 : ℝ)..r, hE s) - ∫ s in (0 : ℝ)..r, s * hE s)) 0 u := fun u ↦
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).sub
      (((hasDerivAt_id u).mul (intervalIntegral.integral_hasDerivAt_right
        (hcE.intervalIntegrable 0 u) hcE.stronglyMeasurable.stronglyMeasurableAtFilter
        hcE.continuousAt)).sub (intervalIntegral.integral_hasDerivAt_right
        ((continuous_id.mul hcE).intervalIntegrable 0 u)
        (continuous_id.mul hcE).stronglyMeasurable.stronglyMeasurableAtFilter
        (continuous_id.mul hcE).continuousAt))).congr_deriv (by simp)
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hD u).differentiableAt)
    (fun u ↦ (hD u).deriv) t 0
  simp only [intervalIntegral.integral_same, zero_mul, sub_self, sub_eq_zero] at hconst
  have hlhs : ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, hE s =
      ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, h s :=
    intervalIntegral.integral_congr fun τ hτ ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hτ; rw [uIcc_of_le hτ.1] at hs
      simp [hE, min_eq_left (hs.2.trans hτ.2), max_eq_right hs.1]
  have hrhs : ∫ s in (0 : ℝ)..t, (t - s) * hE s = ∫ s in (0 : ℝ)..t, (t - s) * h s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [hE, min_eq_left hs.2, max_eq_right hs.1]
  rw [← hlhs, hconst, ← hrhs]
  have hi1 : IntervalIntegrable (fun s ↦ t * hE s) volume 0 t :=
    (continuous_const.mul hcE).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable (fun s ↦ s * hE s) volume 0 t :=
    (continuous_id.mul hcE).intervalIntegrable 0 t
  simpa only [sub_mul, intervalIntegral.integral_const_mul] using
    (intervalIntegral.integral_sub hi1 hi2).symm

private lemma zero_beta_sol_duhamel_identity {α T : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T f 0 u) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Ico 0 T ×ˢ univ) ∧
      ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
        u t x - f x = α * ∫ s in (0 : ℝ)..t, (t - s) * (deriv (u s) x) ^ 2 := by
  rcases isCosmologicalWaveSolBefore_iff.mp hsol with ⟨hT, hc1, hc2, hu0, hut0, hpde⟩
  have hfc : ContinuousOn (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ)) (Ico 0 T ×ˢ univ) :=
    hc1.continuousOn_fderivWithin
      (UniqueDiffOn.prod (uniqueDiffOn_Ico 0 T) (uniqueDiffOn_univ (E := ℝ))) (by simp)
  have hfh : ∀ p ∈ Ico 0 T ×ˢ univ, HasFDerivWithinAt (uncurry u)
      (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) p) (Ico 0 T ×ˢ univ) p :=
    fun p hp ↦ ((hc1.differentiableOn (by simp)) p hp).hasFDerivWithinAt
  let ut : ℝ → ℝ → ℝ := fun s x ↦ fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (s, x) (1, 0)
  let ux : ℝ → ℝ → ℝ := fun s x ↦ fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (s, x) (0, 1)
  have hut_cont : ContinuousOn (uncurry ut) (Ico 0 T ×ˢ univ) :=
    hfc.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hux_cont : ContinuousOn (uncurry ux) (Ico 0 T ×ˢ univ) :=
    hfc.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  have hut_deriv : ∀ s ∈ Ico 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun r ↦ u r x) (ut s x) (Ico 0 T) s := fun s hs x ↦ by
    simpa [ut, Function.comp_def, uncurry] using ((hfh (s, x) ⟨hs, mem_univ x⟩).comp s
      ((hasFDerivWithinAt_id s (Ico 0 T)).prodMk (hasFDerivWithinAt_const (𝕜 := ℝ) x s (Ico 0 T)))
      (fun r hr ↦ (⟨hr, mem_univ x⟩ : (r, x) ∈ Ico 0 T ×ˢ univ))).hasDerivWithinAt
  have hux_eq : ∀ s ∈ Ico 0 T, ∀ x : ℝ, deriv (u s) x = ux s x := fun s hs x ↦ by
    have hc := (hfh (s, x) ⟨hs, mem_univ x⟩).comp x
      (((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt (s := univ))
      (fun y _ ↦ ⟨hs, mem_univ y⟩)
    exact (by simpa [ux, Function.comp_def, uncurry] using
      (hc.hasFDerivAt Filter.univ_mem).hasDerivAt : HasDerivAt (u s) (ux s x) x).deriv
  refine ⟨hux_cont.congr fun p hp ↦ hux_eq p.1 hp.1 p.2, fun t ht x ↦ ?_⟩
  have hut_0 : ut 0 x = 0 := by
    have h0u := uniqueDiffOn_Ico 0 T 0 ⟨le_rfl, hT⟩
    simpa using ((hut_deriv 0 ⟨le_rfl, hT⟩ x).derivWithin h0u).symm.trans
      (((hut0 x).mono Ico_subset_Ici_self).derivWithin h0u)
  have hut_d2 : ∀ s ∈ Ioo 0 T, HasDerivAt (fun r ↦ ut r x) (α * (ux s x) ^ 2) s := fun s hs ↦ by
    have hc2_s : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (fun r ↦ u r x) (Ioo 0 T) :=
      (by norm_num : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1) ▸
        (hc2.comp (contDiffOn_id.prodMk contDiffOn_const) fun r hr ↦ ⟨hr, mem_univ x⟩)
    have hdiff_d : DifferentiableAt ℝ (fun r ↦ deriv (fun q ↦ u q x) r) s :=
      (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hc2_s).2.2.differentiableOn
        (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hdeq : (fun r ↦ deriv (fun q ↦ u q x) r) =ᶠ[𝓝 s] fun r ↦ ut r x :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ ((hut_deriv r
        (Ioo_subset_Ico_self hr) x).hasDerivAt
          (mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Ico_self)).deriv
    have hpde_s := hpde s hs x
    rw [zero_mul, add_zero, hux_eq s (Ioo_subset_Ico_self hs) x] at hpde_s
    exact (hdiff_d.hasDerivAt.congr_of_eventuallyEq hdeq.symm).congr_deriv hpde_s
  have hp_map : MapsTo (fun s ↦ (s, x)) (Icc 0 t) (Ico 0 T ×ˢ univ) :=
    fun _ hs ↦ ⟨⟨hs.1, hs.2.trans_lt ht.2⟩, mem_univ x⟩
  have hline : ContinuousOn (fun s ↦ (s, x)) (Icc 0 t) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hut_cont_t : ContinuousOn (fun s ↦ ut s x) (Icc 0 t) := hut_cont.comp hline hp_map
  have hux2_cont : ContinuousOn (fun s ↦ (ux s x) ^ 2) (Icc 0 t) :=
    (hux_cont.comp hline hp_map).pow 2
  have hut_int : ∀ τ ∈ Icc 0 t, ut τ x = α * ∫ s in (0 : ℝ)..τ, (ux s x) ^ 2 := fun τ hτ ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
      (hut_cont_t.mono (Icc_subset_Icc_right hτ.2))
      (fun s hs ↦ hut_d2 s ⟨hs.1, lt_trans hs.2 (lt_of_le_of_lt hτ.2 ht.2)⟩)
      ((continuousOn_const.mul (hux2_cont.mono (Icc_subset_Icc_right hτ.2))).mono
        (by rw [uIcc_of_le hτ.1])).intervalIntegrable
    rw [hut_0, sub_zero, intervalIntegral.integral_const_mul] at hint; exact hint.symm
  have hu_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (hc1.continuousOn.comp hline hp_map)
    (fun τ hτ ↦ (hut_deriv τ ⟨le_of_lt hτ.1, lt_trans hτ.2 ht.2⟩ x).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ⟨hτ.1, lt_trans hτ.2 ht.2⟩) Ioo_subset_Ico_self))
    (hut_cont_t.mono (by rw [uIcc_of_le ht.1.le])).intervalIntegrable
  dsimp only [Function.comp_def, uncurry] at hu_int
  rw [hu0 x] at hu_int
  have hdb : ∫ τ in (0 : ℝ)..t, ut τ x =
      α * ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, (ux s x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ hτ ↦ hut_int τ (by rwa [← uIcc_of_le ht.1.le])
  rw [← hu_int, hdb, intervalIntegral_double_eq_mul_sub_on ht.1.le hux2_cont]
  exact congrArg (α * ·) (intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1.le] at hs; rw [hux_eq s ⟨hs.1, hs.2.trans_lt ht.2⟩ x])

private lemma inner_tendsto_eq_zero_of_bd {δ M Cψ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ → ℝ}
    {g₀ : ℝ → ℝ} {ψ : ℝ → ℂ} (hg_mem2 : ∀ t ∈ Ioo 0 δ, MemLp (g t) 2 volume)
    (hg₀_mem2 : MemLp (fun x : ℝ ↦ (g₀ x : ℂ)) 2 volume)
    (hg_bd : ∀ t ∈ Ioo 0 δ, ∫ x : ℝ, (g t x) ^ 2 ≤ M)
    (hg_lim : ∀ x : ℝ, Tendsto (fun t ↦ g t x) (𝓝[>] 0) (𝓝 (g₀ x)))
    (hψ_int : Integrable ψ volume) (hψ_mem2 : MemLp ψ 2 volume)
    (hψ_bd : ∀ x : ℝ, ‖ψ x‖ ≤ Cψ) (hCψ : 0 < Cψ)
    (hg_orth : ∀ t ∈ Ioo 0 δ, ∫ x : ℝ, inner ℂ (g t x : ℂ) (ψ x) = 0) :
    ∫ x : ℝ, inner ℂ (g₀ x : ℂ) (ψ x) = 0 := by
  have hg₀_sq := integrable_sq_of_memLp_real hg₀_mem2
  have hg₀_meas : AEStronglyMeasurable g₀ volume := by
    simpa [Function.comp_def] using (Complex.reCLM.comp_memLp' hg₀_mem2).aestronglyMeasurable
  let C_tot : ℝ := 2 * M + 2 * ∫ x : ℝ, (g₀ x) ^ 2
  have hC_tot : 0 ≤ C_tot := add_nonneg (mul_nonneg two_pos.le
    ((MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _).trans
      (hg_bd (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩)))
    (mul_nonneg two_pos.le (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
  have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  let B : ℝ := 2 * Cψ * (C_tot + 1) / ε
  have hB : 0 < B := by dsimp [B]; positivity
  have hmin_meas : ∀ t ∈ Ioo 0 δ,
      AEStronglyMeasurable (fun x ↦ min |g₀ x - g t x| B * ‖ψ x‖) volume := fun t ht ↦
    (((continuous_id.min continuous_const).comp continuous_abs).comp_aestronglyMeasurable
      (hg₀_meas.sub (hg_mem2 t ht).aestronglyMeasurable)).mul hψ_int.norm.aestronglyMeasurable
  have hmin_bd : ∀ t x, ‖min |g₀ x - g t x| B * ‖ψ x‖‖ ≤ B * ‖ψ x‖ := fun t x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (le_min (abs_nonneg _) hB.le) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  have hbody_lim : Tendsto (fun t : ℝ ↦ ∫ x : ℝ, min |g₀ x - g t x| B * ‖ψ x‖) (𝓝[>] 0) (𝓝 0) := by
    have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ B * ‖ψ x‖) (F := fun t x ↦ min |g₀ x - g t x| B * ‖ψ x‖) (μ := volume)
      (hIoo.mono hmin_meas) (.of_forall fun t ↦ .of_forall (hmin_bd t))
      (hψ_int.norm.const_mul B) (.of_forall fun x ↦ by
        simpa [sub_self, abs_zero, min_eq_left hB.le] using
          (((tendsto_const_nhds.sub (hg_lim x)).abs).min tendsto_const_nhds).mul_const ‖ψ x‖)
    simpa [min_eq_left hB.le] using hlim
  obtain ⟨t, ht_Ioo, ht_body⟩ :=
    (hIoo.and (Metric.tendsto_nhds.mp hbody_lim _ (by positivity : 0 < ε / 2))).exists
  have ht_lt : ∫ x : ℝ, min |g₀ x - g t x| B * ‖ψ x‖ < ε / 2 := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦
      mul_nonneg (le_min (abs_nonneg _) hB.le) (norm_nonneg _))] at ht_body
  have hgt_mem2 : MemLp (fun x : ℝ ↦ (g t x : ℂ)) 2 volume := (hg_mem2 t ht_Ioo).ofReal
  have hgt_sq := integrable_sq_of_memLp_real hgt_mem2
  have hdiff_sq : Integrable (fun x : ℝ ↦ (g₀ x - g t x) ^ 2) volume :=
    ((hg₀_sq.add hgt_sq).const_mul 2).mono'
      ((hg₀_meas.sub (hg_mem2 t ht_Ioo).aestronglyMeasurable).pow 2) (.of_forall fun x ↦ by
        simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (g₀ x + g t x)])
  have hdiff_sq_le : ∫ x : ℝ, (g₀ x - g t x) ^ 2 ≤ C_tot := by
    have h2 := integral_mono hdiff_sq ((hgt_sq.const_mul 2).add (hg₀_sq.const_mul 2)) fun x ↦ by
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (g₀ x + g t x)]
    simp only [Pi.add_apply] at h2
    rw [integral_add (hgt_sq.const_mul 2) (hg₀_sq.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h2
    dsimp [C_tot]; linarith [hg_bd t ht_Ioo]
  have hsplit : ∫ x : ℝ, inner ℂ (g₀ x : ℂ) (ψ x) =
      ∫ x : ℝ, inner ℂ ((g₀ x - g t x : ℝ) : ℂ) (ψ x) := by
    simp only [Complex.ofReal_sub, inner_sub_left]
    rw [integral_sub (integrable_inner_of_memLp hg₀_mem2 hψ_mem2)
      (integrable_inner_of_memLp hgt_mem2 hψ_mem2), hg_orth t ht_Ioo, sub_zero]
  have hint_min : Integrable (fun x : ℝ ↦ min |g₀ x - g t x| B * ‖ψ x‖) volume :=
    (hψ_int.norm.const_mul B).mono' (hmin_meas t ht_Ioo) (.of_forall (hmin_bd t))
  have hi_diff := integrable_inner_of_memLp ((hg₀_mem2.sub hgt_mem2).ae_eq
    (.of_forall fun x ↦ (Complex.ofReal_sub (g₀ x) (g t x)).symm)) hψ_mem2
  have h1 := integral_mono hi_diff.norm (hint_min.add (hdiff_sq.const_mul (Cψ / B))) fun x ↦ by
    have hn := norm_inner_le_norm (𝕜 := ℂ) ((g₀ x - g t x : ℝ) : ℂ) (ψ x)
    rw [Complex.norm_real, Real.norm_eq_abs] at hn
    have hi2 : |g₀ x - g t x| ≤ min |g₀ x - g t x| B + (g₀ x - g t x) ^ 2 / B := by
      rcases le_or_gt |g₀ x - g t x| B with hle | hgt
      · rw [min_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
      · have hsq : |g₀ x - g t x| * B ≤ (g₀ x - g t x) ^ 2 := by
          rw [← sq_abs]; nlinarith [sq_nonneg (|g₀ x - g t x| - B)]
        linarith [(le_div_iff₀ hB).mpr hsq, min_eq_right hgt.le, hB]
    calc ‖inner ℂ ((g₀ x - g t x : ℝ) : ℂ) (ψ x)‖ ≤ |g₀ x - g t x| * ‖ψ x‖ := hn
      _ ≤ (min |g₀ x - g t x| B + (g₀ x - g t x) ^ 2 / B) * ‖ψ x‖ :=
          mul_le_mul_of_nonneg_right hi2 (norm_nonneg _)
      _ ≤ min |g₀ x - g t x| B * ‖ψ x‖ + (Cψ / B) * (g₀ x - g t x) ^ 2 := by
          rw [add_mul, show ((g₀ x - g t x) ^ 2 / B) * ‖ψ x‖ =
            (‖ψ x‖ / B) * (g₀ x - g t x) ^ 2 by ring]
          gcongr; exact hψ_bd x
  simp only [Pi.add_apply] at h1
  rw [integral_add hint_min (hdiff_sq.const_mul _), MeasureTheory.integral_const_mul] at h1
  have hne : C_tot + 1 ≠ 0 := by linarith [hC_tot]
  have h2 : (Cψ / B) * ∫ x : ℝ, (g₀ x - g t x) ^ 2 < ε / 2 :=
    (mul_lt_mul_of_pos_left (by linarith [hdiff_sq_le] :
      ∫ x : ℝ, (g₀ x - g t x) ^ 2 < C_tot + 1) (by positivity)).trans_eq
      (by dsimp [B]; field_simp [hCψ.ne', hne, hε.ne'])
  rw [hsplit]
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans (by linarith)

private lemma exists_tent_test {c d : ℝ} (hcd : c < d) :
    ∃ θ : ℝ → ℂ, Integrable θ volume ∧ MemLp θ 2 volume ∧
      (∀ ξ : ℝ, ‖θ ξ‖ ≤ (d - c) / 2) ∧ (∀ ξ : ℝ, ξ ∉ Icc c d → θ ξ = 0) ∧
      (∀ ξ : ℝ, (θ ξ).im = 0) ∧ (∀ ξ : ℝ, 0 ≤ (θ ξ).re) ∧
      (∀ ξ ∈ Ioo c d, 0 < (θ ξ).re) ∧ Integrable (𝓕⁻ θ) volume ∧
      MemLp (𝓕⁻ θ) 2 volume ∧ (∀ x : ℝ, ‖𝓕⁻ θ x‖ ≤ (d - c) ^ 2 / 2) := by
  let c' : ℝ := c / 2; let d' : ℝ := d / 2
  have hc'd' : c' < d' := by dsimp [c', d']; linarith
  have hdc' : d' - c' = (d - c) / 2 := by dsimp [c', d']; ring
  let φ : ℝ → ℂ := (Icc c' d').indicator fun _ ↦ (1 : ℂ)
  have hφ_int : Integrable φ volume := integrable_indicator_Icc_const _ _ _
  have hφ_mem2 : MemLp φ 2 volume :=
    memLp_two_of_bdd hφ_int (C := 1) fun ξ ↦ by by_cases h : ξ ∈ Icc c' d' <;> simp [φ, h]
  let θ : ℝ → ℂ := MeasureTheory.convolution φ φ (ContinuousLinearMap.mul ℝ ℂ) volume
  have hθ_con : ∀ ξ : ℝ, ConvolutionExistsAt φ φ ξ (ContinuousLinearMap.mul ℝ ℂ) volume := fun ξ ↦
    hφ_int.norm.mono' (hφ_int.aestronglyMeasurable.convolution_integrand_snd
      (ContinuousLinearMap.mul ℝ ℂ) hφ_int.aestronglyMeasurable ξ) (.of_forall fun η ↦ by
        rw [ContinuousLinearMap.mul_apply', norm_mul]
        have hbd : ‖φ (ξ - η)‖ ≤ 1 := by by_cases h : ξ - η ∈ Icc c' d' <;> simp [φ, h]
        simpa using mul_le_mul_of_nonneg_left hbd (norm_nonneg (φ η)))
  have hθ_int : Integrable θ volume :=
    hφ_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hφ_int
  have hθ_bd : ∀ ξ : ℝ, ‖θ ξ‖ ≤ (d - c) / 2 := fun ξ ↦ by
    rw [← hdc']; dsimp only [θ]; rw [convolution_def]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ((integral_mono
      (hθ_con ξ).integrable.norm (integrable_indicator_Icc_const c' d' (1 : ℝ)) fun η ↦ by
        rw [ContinuousLinearMap.mul_apply', norm_mul]
        by_cases h1 : η ∈ Icc c' d' <;> by_cases h2 : ξ - η ∈ Icc c' d' <;>
          simp [φ, h1, h2]).trans_eq ?_)
    rw [integral_indicator_Icc_const hc'd'.le, mul_one]
  have hθ_mem2 : MemLp θ 2 volume := memLp_two_of_bdd hθ_int hθ_bd
  have hθ_supp : ∀ ξ : ℝ, ξ ∉ Icc c d → θ ξ = 0 := fun ξ hξ ↦ by
    dsimp only [θ]; rw [convolution_def]
    refine integral_eq_zero_of_ae (.of_forall fun η ↦ ?_)
    dsimp only [Pi.zero_apply]; rw [ContinuousLinearMap.mul_apply']
    by_cases h1 : η ∈ Icc c' d'
    · have h2 : ξ - η ∉ Icc c' d' := fun hm ↦ hξ
        ⟨by dsimp [c'] at *; linarith [h1.1, hm.1], by dsimp [d'] at *; linarith [h1.2, hm.2]⟩
      simp [φ, h1, h2]
    · simp [φ, h1]
  have hθ_re_eq : ∀ ξ : ℝ, (θ ξ).re = ∫ η : ℝ, (φ η * φ (ξ - η)).re := fun ξ ↦ by
    dsimp only [θ]; rw [convolution_def]
    simpa [ContinuousLinearMap.mul_apply'] using
      (Complex.reCLM.integral_comp_comm (hθ_con ξ).integrable).symm
  have hθ_im : ∀ ξ : ℝ, (θ ξ).im = 0 := fun ξ ↦ by
    dsimp only [θ]
    rw [convolution_def, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (hθ_con ξ).integrable]
    refine integral_eq_zero_of_ae (.of_forall fun η ↦ ?_)
    dsimp only [Pi.zero_apply]; change (φ η * φ (ξ - η)).im = 0
    by_cases h1 : η ∈ Icc c' d' <;> by_cases h2 : ξ - η ∈ Icc c' d' <;> simp [φ, h1, h2]
  have hθ_re_nonneg : ∀ ξ : ℝ, 0 ≤ (θ ξ).re := fun ξ ↦ by
    rw [hθ_re_eq]; refine MeasureTheory.integral_nonneg fun η ↦ ?_
    by_cases h1 : η ∈ Icc c' d' <;> by_cases h2 : ξ - η ∈ Icc c' d' <;> simp [φ, h1, h2]
  have hθ_re_pos : ∀ ξ ∈ Ioo c d, 0 < (θ ξ).re := fun ξ hξ ↦ by
    rw [hθ_re_eq]
    let p : ℝ := max c' (ξ - d'); let q : ℝ := min d' (ξ - c')
    have hpq : p < q := lt_min (max_lt hc'd' (by dsimp [d'] at *; linarith [hξ.2]))
      (max_lt (by dsimp [c'] at *; linarith [hξ.1]) (by dsimp [c', d'] at *; linarith))
    have hint_re : Integrable (fun η : ℝ ↦ (φ η * φ (ξ - η)).re) volume := by
      simpa [ContinuousLinearMap.mul_apply'] using
        Complex.reCLM.integrable_comp (hθ_con ξ).integrable
    have hmono := integral_mono (integrable_indicator_Icc_const p q (1 : ℝ)) hint_re fun η ↦ by
      by_cases hη : η ∈ Icc p q
      · have h1 : η ∈ Icc c' d' := ⟨(le_max_left _ _).trans hη.1, hη.2.trans (min_le_left _ _)⟩
        have h2 : ξ - η ∈ Icc c' d' :=
          ⟨by linarith [hη.2.trans (min_le_right _ _)], by linarith [(le_max_right _ _).trans hη.1]⟩
        simp [φ, h1, h2, hη]
      · rw [indicator_of_notMem hη]
        by_cases h1 : η ∈ Icc c' d' <;> by_cases h2 : ξ - η ∈ Icc c' d' <;> simp [φ, h1, h2]
    rw [integral_indicator_Icc_const hpq.le, mul_one] at hmono
    exact lt_of_lt_of_le (sub_pos.mpr hpq) hmono
  have hψ_int : Integrable (𝓕⁻ θ) volume := by
    have hψ_eq : ∀ x : ℝ, 𝓕⁻ θ x = (𝓕⁻ φ x) ^ 2 := fun x ↦ by
      have hconv : θ = MeasureTheory.convolution φ φ (ContinuousLinearMap.mul ℂ ℂ) volume := rfl
      rw [Real.fourierInv_eq_fourier_neg, hconv,
        Real.fourier_mul_convolution_eq hφ_int hφ_int, ← Real.fourierInv_eq_fourier_neg, sq]
    have hφ_inv : MemLp (𝓕⁻ φ) 2 volume :=
      (Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hφ_mem2.toLp φ))).ae_eq
        (coeFn_fourierInv_toLp hφ_int hφ_mem2)
    exact ((memLp_two_iff_integrable_sq_norm hφ_inv.aestronglyMeasurable).mp hφ_inv).mono'
      hθ_int.continuous_fourierInv.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [hψ_eq x, norm_pow])
  have hψ_mem2 : MemLp (𝓕⁻ θ) 2 volume :=
    (Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hθ_mem2.toLp θ))).ae_eq
      (coeFn_fourierInv_toLp hθ_int hθ_mem2)
  have hψ_bd : ∀ x : ℝ, ‖𝓕⁻ θ x‖ ≤ (d - c) ^ 2 / 2 := fun x ↦ by
    rw [Real.fourierInv_eq']
    have hint_eq : (∫ ξ : ℝ, ‖Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) *
        Complex.I) • θ ξ‖) = ∫ ξ : ℝ, ‖θ ξ‖ :=
      MeasureTheory.integral_congr_ae (.of_forall fun ξ ↦ by
        dsimp only; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (hint_eq.le.trans
      ((integral_mono hθ_int.norm (integrable_indicator_Icc_const c d ((d - c) / 2))
        fun ξ ↦ ?_).trans_eq ?_))
    · by_cases hξ : ξ ∈ Icc c d
      · rw [indicator_of_mem hξ]; exact hθ_bd ξ
      · rw [indicator_of_notMem hξ, hθ_supp ξ hξ, norm_zero]
    · rw [integral_indicator_Icc_const hcd.le]; ring
  exact ⟨θ, hθ_int, hθ_mem2, hθ_bd, hθ_supp, hθ_im, hθ_re_nonneg, hθ_re_pos, hψ_int, hψ_mem2,
    hψ_bd⟩

private lemma weak_compactFourier_contradiction {R σ δ α : ℝ} (hR : 0 < R)
    (hσ : σ < R / Real.pi) (hδ : 0 < δ) (hα : α ≠ 0) {g : ℝ → ℝ → ℝ}
    (hg_fs : ∀ t ∈ Ioo 0 δ, ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (g t x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat))
    (hg_bd : ∃ M : ℝ, ∀ t ∈ Ioo 0 δ, ∫ x : ℝ, (g t x) ^ 2 ≤ M)
    (hg_lim : ∀ x : ℝ, Tendsto (fun t ↦ g t x) (𝓝[>] 0)
      (𝓝 (α * (deriv (fun y ↦ Real.sinc (R * y)) x) ^ 2))) : False := by
  obtain ⟨M, hM⟩ := hg_bd
  let a' : ℝ := max σ (R / (2 * Real.pi))
  have ha' : a' < R / Real.pi := max_lt hσ
    (by rw [div_lt_div_iff_of_pos_left hR (by positivity) Real.pi_pos]; linarith [Real.pi_pos])
  let c : ℝ := (2 * a' + R / Real.pi) / 3; let d : ℝ := (a' + 2 * (R / Real.pi)) / 3
  have hcd_mem : Icc c d ⊆ Ioo (R / (2 * Real.pi)) (R / Real.pi) := fun ξ hξ ↦
    ⟨lt_of_le_of_lt (le_max_right _ _) (by dsimp [c] at hξ; linarith [hξ.1]),
     lt_of_le_of_lt hξ.2 (by dsimp [d]; linarith)⟩
  have hcd_gt : ∀ ξ ∈ Icc c d, σ < |ξ| := fun ξ hξ ↦ by
    rw [abs_of_pos (lt_trans (by positivity) (hcd_mem hξ).1)]
    exact lt_of_le_of_lt (le_max_left _ _) (by dsimp [c] at hξ; linarith [hξ.1])
  have hcd : c < d := by dsimp [c, d]; linarith
  obtain ⟨θ, hθ_int, hθ_mem2, hθ_bd, hθ_supp, hθ_im, hθ_re_nonneg, hθ_re_pos, hψ_int,
    hψ_mem2, hψ_bd⟩ := exists_tent_test hcd
  let ψLp : Lp (α := ℝ) ℂ 2 volume := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hθ_mem2.toLp θ)
  let ψ : ℝ → ℂ := 𝓕⁻ θ
  have hψ_ae : (ψLp : ℝ → ℂ) =ᵐ[volume] ψ := coeFn_fourierInv_toLp hθ_int hθ_mem2
  have hg_orth : ∀ t ∈ Ioo 0 δ, ∫ x : ℝ, inner ℂ (g t x : ℂ) (ψ x) = 0 := fun t ht ↦ by
    obtain ⟨fHat, hvan, hae⟩ := hg_fs t ht
    have hgt_mem2 : MemLp (fun x : ℝ ↦ (g t x : ℂ)) 2 volume :=
      (Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)).ae_eq hae.symm
    have hto : hgt_mem2.toLp (fun x : ℝ ↦ (g t x : ℂ)) = (Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat :=
      Lp.ext (hgt_mem2.coeFn_toLp.trans hae)
    have hinner_f : inner ℂ fHat (hθ_mem2.toLp θ) = 0 := by
      rw [MeasureTheory.L2.inner_def]; refine integral_eq_zero_of_ae ?_
      filter_upwards [hvan, hθ_mem2.coeFn_toLp] with ξ hξ1 hξ2
      rw [hξ2]; dsimp only [Pi.zero_apply]; by_cases hξ : ξ ∈ Icc c d
      · rw [hξ1 (hcd_gt ξ hξ), inner_zero_left]
      · rw [hθ_supp ξ hξ, inner_zero_right]
    have hinner_eq : inner ℂ (hgt_mem2.toLp _) ψLp = 0 := by
      rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map, hto,
        (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
      dsimp only [ψLp]; rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]; exact hinner_f
    rw [MeasureTheory.L2.inner_def] at hinner_eq
    exact (MeasureTheory.integral_congr_ae
      ((hψ_ae.and hgt_mem2.coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ by rw [h1, h2])).symm.trans hinner_eq
  let g₀ : ℝ → ℝ := fun x ↦ α * (deriv (fun y ↦ Real.sinc (R * y)) x) ^ 2
  have hg₀_mem2 : MemLp (fun x : ℝ ↦ (g₀ x : ℂ)) 2 volume :=
    (show (fun x : ℝ ↦ (g₀ x : ℂ)) = (α : ℂ) • fun x : ℝ ↦
      (((deriv (fun y ↦ Real.sinc (R * y)) x) ^ 2 : ℝ) : ℂ) from funext fun _ ↦ by
        simp [g₀, smul_eq_mul]) ▸ (memLp_deriv_scaled_sinc_sq R hR).const_smul (α : ℂ)
  have hg₀_orth := inner_tendsto_eq_zero_of_bd hδ
    (fun t ht ↦ memLp_two_real_of_fourierSupport (hg_fs t ht)) hg₀_mem2
    hM hg_lim hψ_int hψ_mem2 hψ_bd (by have := sub_pos.mpr hcd; positivity) hg_orth
  have hΨ_mem2 := memLp_two_sincDerivSqSpec hR
  have hg₀_lp : hg₀_mem2.toLp (fun x : ℝ ↦ (g₀ x : ℂ)) =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((α : ℂ) • hΨ_mem2.toLp (sincDerivSqSpec R)) := by
    rw [map_smul]; apply Lp.ext
    filter_upwards [hg₀_mem2.coeFn_toLp,
      Lp.coeFn_smul (α : ℂ) ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hΨ_mem2.toLp (sincDerivSqSpec R))),
      coeFn_fourierInv_toLp (integrable_sincDerivSqSpec R) hΨ_mem2]
      with x hx1 hx2 hx3
    rw [hx1, hx2]; dsimp only [Pi.smul_apply]; rw [hx3, fourierInv_sincDerivSqSpec hR x]
    simp [g₀, smul_eq_mul]
  have hpl_spec : inner ℂ ((α : ℂ) • hΨ_mem2.toLp (sincDerivSqSpec R)) (hθ_mem2.toLp θ) = 0 := by
    have heq := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.inner_map_map
      ((α : ℂ) • hΨ_mem2.toLp (sincDerivSqSpec R)) (hθ_mem2.toLp θ)
    change inner ℂ ((Lp.fourierTransformₗᵢ ℝ ℂ).symm
      ((α : ℂ) • hΨ_mem2.toLp (sincDerivSqSpec R))) ψLp = _ at heq
    rw [← hg₀_lp, MeasureTheory.L2.inner_def] at heq
    exact heq.symm.trans ((MeasureTheory.integral_congr_ae
      ((hg₀_mem2.coeFn_toLp.and hψ_ae).mono fun x ⟨h1, h2⟩ ↦ by rw [h1, h2])).trans hg₀_orth)
  have hspec_int : ∫ ξ in Icc c d, (θ ξ).re * (sincDerivSqSpec R ξ).re = 0 := by
    have hre : ∫ ξ : ℝ, inner ℂ ((α : ℂ) * sincDerivSqSpec R ξ) (θ ξ) = 0 := by
      rw [← hpl_spec, MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (α : ℂ) (hΨ_mem2.toLp (sincDerivSqSpec R)),
        hΨ_mem2.coeFn_toLp, hθ_mem2.coeFn_toLp] with ξ h1 h2 h3
      rw [h1]; dsimp only [Pi.smul_apply]; rw [h2, h3, smul_eq_mul]
    have h1 : ∫ ξ : ℝ, (inner ℂ ((α : ℂ) * sincDerivSqSpec R ξ) (θ ξ)).re = 0 := by
      rw [show (fun ξ : ℝ ↦ (inner ℂ ((α : ℂ) * sincDerivSqSpec R ξ) (θ ξ)).re) = fun ξ ↦
          Complex.reCLM (inner ℂ ((α : ℂ) * sincDerivSqSpec R ξ) (θ ξ)) from rfl,
        Complex.reCLM.integral_comp_comm
          (integrable_inner_of_memLp (hΨ_mem2.const_mul (α : ℂ)) hθ_mem2), hre, map_zero]
    rw [show (fun ξ : ℝ ↦ (inner ℂ ((α : ℂ) * sincDerivSqSpec R ξ) (θ ξ)).re) =
        (Icc c d).indicator fun ξ ↦ α * ((θ ξ).re * (sincDerivSqSpec R ξ).re) from
      funext fun ξ ↦ by
        by_cases hξ : ξ ∈ Icc c d
        · rw [indicator_of_mem hξ, RCLike.inner_apply,
            show θ ξ = ((θ ξ).re : ℂ) from Complex.ext (by simp) (by simp [hθ_im ξ])]
          simp; ring
        · simp [indicator_of_notMem hξ, hθ_supp ξ hξ],
      MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_const_mul,
      mul_eq_zero] at h1
    exact h1.resolve_left hα
  have hint_prod : IntegrableOn (fun ξ : ℝ ↦ -((θ ξ).re * (sincDerivSqSpec R ξ).re))
      (Icc c d) volume :=
    (((Complex.reCLM.integrable_comp (integrable_sincDerivSqSpec R)).norm.const_mul
      ((d - c) / 2)).mono' ((Complex.reCLM.integrable_comp hθ_int).aestronglyMeasurable.mul
      (Complex.reCLM.integrable_comp (integrable_sincDerivSqSpec R)).aestronglyMeasurable).neg
      (.of_forall fun ξ ↦ by
        dsimp only [Pi.neg_apply, Pi.mul_apply, Complex.reCLM_apply]
        rw [norm_neg, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm (θ ξ)).trans (hθ_bd ξ))
          (abs_nonneg _))).integrableOn
  have hpos_int : 0 < ∫ ξ in Icc c d, -((θ ξ).re * (sincDerivSqSpec R ξ).re) :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Icc).mono fun ξ hξ ↦ neg_nonneg.mpr <|
        mul_nonpos_of_nonneg_of_nonpos (hθ_re_nonneg ξ) (sincDerivSqSpec_re_neg hR (hcd_mem hξ)).le)
      hint_prod).mpr <| lt_of_lt_of_le
      (by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hcd)
      (measure_mono fun ξ hξ ↦ ⟨ne_of_gt (neg_pos.mpr (mul_neg_of_pos_of_neg (hθ_re_pos ξ hξ)
        (sincDerivSqSpec_re_neg hR (hcd_mem (Ioo_subset_Icc_self hξ))))), Ioo_subset_Icc_self hξ⟩)
  rw [MeasureTheory.integral_neg, hspec_int, neg_zero] at hpos_int
  exact lt_irrefl 0 hpos_int

/-- **Direct classical PDE disproof against `IsCosmologicalWaveSolBefore`**: there is no
classical forward-time solution `u` of $\partial_t^2 u = \alpha (\partial_x u)^2$ ($\alpha \ne 0$,
$\beta = 0$) from initial displacement `Real.sinc (R * x)` and initial velocity `0` whose slices
`u t` keep `L²` Fourier support inside `[-σ, σ]` for some `σ < R / Real.pi` and satisfy the
Duhamel `L²`-deviation bound `∫ x, (u t x - Real.sinc (R * x)) ^ 2 ≤ C * t ^ 4` near `t = 0⁺`. -/
theorem no_compactFourier_classical_sol_of_sinc_of_L2_diff_sq_le {R σ T α : ℝ} (hR : 0 < R)
    (hσ : σ < R / Real.pi) (hT : 0 < T) (hα : α ≠ 0) {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T (fun x ↦ Real.sinc (R * x)) 0 u)
    (hfs : ∀ t ∈ Ico 0 T, ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (u t x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat))
    (hbd : ∃ δ ∈ Ioo 0 T, ∃ C : ℝ, ∀ t ∈ Ioo 0 δ,
      ∫ x : ℝ, (u t x - Real.sinc (R * x)) ^ 2 ≤ C * t ^ 4) : False := by
  obtain ⟨δ, hδ, C, hC⟩ := hbd
  obtain ⟨hux_cont, hduh⟩ := zero_beta_sol_duhamel_identity hsol
  have hu0_eq : u 0 = fun y ↦ Real.sinc (R * y) :=
    funext (isCosmologicalWaveSolBefore_iff.mp hsol).2.2.2.1
  have hf_fs := fourierSupport_of_ae_eq (hfs 0 ⟨le_rfl, hT⟩) (.of_forall (congrFun hu0_eq))
  let g : ℝ → ℝ → ℝ := fun t x ↦ (2 / t ^ 2) * (u t x - Real.sinc (R * x))
  have hg_bd : ∃ M : ℝ, ∀ t ∈ Ioo 0 δ, ∫ x : ℝ, (g t x) ^ 2 ≤ M := ⟨4 * C, fun t ht ↦ by
    rw [show (fun x : ℝ ↦ (g t x) ^ 2) = fun x : ℝ ↦ (4 / t ^ 4) * (u t x - Real.sinc (R * x)) ^ 2
      from funext fun _ ↦ by dsimp [g]; ring, MeasureTheory.integral_const_mul]
    calc (4 / t ^ 4) * ∫ x : ℝ, (u t x - Real.sinc (R * x)) ^ 2
        ≤ (4 / t ^ 4) * (C * t ^ 4) := mul_le_mul_of_nonneg_left (hC t ht) (by positivity)
      _ = 4 * C := by field_simp [ht.1.ne']⟩
  have hg_lim : ∀ x : ℝ, Tendsto (fun t ↦ g t x) (𝓝[>] 0)
      (𝓝 (α * (deriv (fun y ↦ Real.sinc (R * y)) x) ^ 2)) := fun x ↦ by
    have hs_cont : ContinuousWithinAt (fun s ↦ (deriv (u s) x) ^ 2) (Ico 0 T) 0 :=
      ((hux_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs ↦ ⟨hs, mem_univ x⟩)).pow 2).continuousWithinAt ⟨le_rfl, hT⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    let ε' : ℝ := ε / (|α| + 1)
    have hε' : 0 < ε' := by dsimp [ε']; positivity
    obtain ⟨η, hη, hη_bd⟩ := Metric.continuousWithinAt_iff.mp hs_cont ε' hε'
    filter_upwards [Ioo_mem_nhdsGT (lt_min hT hη)] with t ht
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have hux2_uIcc : ContinuousOn (fun s ↦ (deriv (u s) x) ^ 2) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1.le]
      exact (hux_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s (hs : s ∈ Icc 0 t) ↦ ⟨⟨hs.1, hs.2.trans_lt htT.2⟩, mem_univ x⟩).pow 2
    let d0 : ℝ := (deriv (fun y ↦ Real.sinc (R * y)) x) ^ 2
    have hlin : ∀ c : ℝ, ∫ s in (0 : ℝ)..t, (t - s) * c = (t ^ 2 / 2) * c := fun c ↦ by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
        intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]; ring
    have heq_t : g t x - α * d0 =
        (2 * α / t ^ 2) * ∫ s in (0 : ℝ)..t, (t - s) * ((deriv (u s) x) ^ 2 - d0) := by
      have hi1 : IntervalIntegrable (fun s ↦ (t - s) * (deriv (u s) x) ^ 2) volume 0 t :=
        ((continuousOn_const.sub continuousOn_id).mul hux2_uIcc).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦ (t - s) * d0) volume 0 t :=
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable
      have hsub := intervalIntegral.integral_sub hi1 hi2
      simp only [← mul_sub] at hsub
      dsimp only [g]; rw [hduh t htT x, hsub, hlin d0]; field_simp [ht.1.ne']
    have hbd_int : |∫ s in (0 : ℝ)..t, (t - s) * ((deriv (u s) x) ^ 2 - d0)| ≤
        (t ^ 2 / 2) * ε' := by
      rw [← Real.norm_eq_abs]
      have hi_lhs :
          IntervalIntegrable (fun s ↦ ‖(t - s) * ((deriv (u s) x) ^ 2 - d0)‖) volume 0 t :=
        ((continuousOn_const.sub continuousOn_id).mul
          (hux2_uIcc.sub continuousOn_const)).norm.intervalIntegrable
      have hi_rhs : IntervalIntegrable (fun s ↦ (t - s) * ε') volume 0 t :=
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1.le
        (f := fun s ↦ (t - s) * ((deriv (u s) x) ^ 2 - d0))).trans
        ((intervalIntegral.integral_mono_on ht.1.le hi_lhs hi_rhs fun s hs ↦ ?_).trans_eq
          (hlin ε'))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs.2)
      have hd := hη_bd ⟨hs.1, hs.2.trans_lt htT.2⟩ (by
        simpa [Real.dist_eq, abs_of_nonneg hs.1] using
          hs.2.trans_lt (ht.2.trans_le (min_le_right _ _)))
      simpa [Real.dist_eq, hu0_eq, d0] using hd.le
    rw [Real.dist_eq, heq_t, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos (sq_pos_of_pos ht.1)]
    calc (2 * |α| / t ^ 2) * |∫ s in (0 : ℝ)..t, (t - s) * ((deriv (u s) x) ^ 2 - d0)|
        ≤ (2 * |α| / t ^ 2) * ((t ^ 2 / 2) * ε') :=
          mul_le_mul_of_nonneg_left hbd_int (by positivity)
      _ = |α| * ε' := by field_simp [ht.1.ne']
      _ < (|α| + 1) * ε' := by nlinarith [hε']
      _ = ε := by dsimp [ε']; field_simp [(by positivity : |α| + 1 ≠ 0)]
  exact weak_compactFourier_contradiction hR hσ hδ.1 hα
    (fun t ht ↦ fourierSupport_smul (2 / t ^ 2)
      (fourierSupport_sub (hfs t ⟨ht.1.le, ht.2.trans hδ.2⟩) hf_fs))
    hg_bd hg_lim

private lemma sq_intervalIntegral_le_mul_integral_sq {h : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hh : ContinuousOn h (Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, h s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, (h s) ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let B : ℝ := ∫ s in (0 : ℝ)..t, h s
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..t, (t * h s - B) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hhu : ContinuousOn h (uIcc 0 t) := by rwa [uIcc_of_le ht]
  have hi1 : IntervalIntegrable (fun s ↦ t ^ 2 * (h s) ^ 2) volume 0 t :=
    (continuousOn_const.mul (hhu.pow 2)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s ↦ 2 * t * B * h s) volume 0 t :=
    (continuousOn_const.mul hhu).intervalIntegrable
  rw [show (fun s ↦ (t * h s - B) ^ 2) = fun s ↦ t ^ 2 * (h s) ^ 2 - 2 * t * B * h s + B ^ 2
      from funext fun _ ↦ by ring,
    intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h0
  nlinarith [nonneg_of_mul_nonneg_right (by dsimp [B] at h0 ⊢; linarith :
    0 ≤ t * (t * (∫ s in (0 : ℝ)..t, (h s) ^ 2) - B ^ 2)) ht_pos]

/-- **Direct classical PDE disproof under a uniform `L⁴` gradient bound**: the Duhamel `L²`
deviation bound `∫ (u t x - sinc(R x))^2 ≤ C * t^4` follows automatically from a uniform
`L⁴` spatial-gradient bound `∫ (deriv (u t) x)^4 ≤ M` on `(0, δ)`, yielding a contradiction
against `IsCosmologicalWaveSolBefore` without assuming the `t ^ 4` bound separately. -/
theorem no_compactFourier_classical_sol_of_sinc_of_memLp_four {R σ T α : ℝ} (hR : 0 < R)
    (hσ : σ < R / Real.pi) (hT : 0 < T) (hα : α ≠ 0) {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T (fun x ↦ Real.sinc (R * x)) 0 u)
    (hfs : ∀ t ∈ Ico 0 T, ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (u t x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat))
    (hmem4 : ∃ δ ∈ Ioo 0 T, ∃ M : ℝ, ∀ t ∈ Ioo 0 δ,
      Integrable (fun x ↦ (deriv (u t) x) ^ 4) volume ∧
        ∫ x : ℝ, (deriv (u t) x) ^ 4 ≤ M) : False := by
  obtain ⟨δ, hδ, M, hM⟩ := hmem4
  obtain ⟨hux_cont, hduh⟩ := zero_beta_sol_duhamel_identity hsol
  refine no_compactFourier_classical_sol_of_sinc_of_L2_diff_sq_le hR hσ hT hα hsol hfs
    ⟨δ, hδ, α ^ 2 * M, fun t ht ↦ ?_⟩
  have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hδ.2⟩
  let G : ℝ → ℝ → ℝ := fun s x ↦ (deriv (u s) x) ^ 4
  have hG_meas : AEStronglyMeasurable (uncurry G) ((volume.restrict (Ioc 0 t)).prod volume) := by
    have hm := ((hux_cont.mono (Set.prod_mono (fun s (hs : s ∈ Icc 0 t) ↦
      ⟨hs.1, hs.2.trans_lt htT.2⟩) Subset.rfl)).pow 4).aestronglyMeasurable
      (μ := volume.prod volume) (measurableSet_Icc.prod MeasurableSet.univ)
    rw [← Measure.restrict_prod_eq_prod_univ] at *
    exact hm.mono_measure
      (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)
  have hae_oo : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), s ∈ Ioo 0 δ :=
    ((ae_restrict_mem measurableSet_Ioc).and
      (ae_restrict_of_ae (ae_iff.mpr (by simp : volume ({t}ᶜᶜ) = 0)))).mono fun _ ⟨hs, hst⟩ ↦
      ⟨hs.1, lt_trans (lt_of_le_of_ne hs.2 hst) ht.2⟩
  have hG_prod : Integrable (uncurry G) ((volume.restrict (Ioc 0 t)).prod volume) :=
    (integrable_prod_iff hG_meas).mpr ⟨hae_oo.mono fun s hs_oo ↦ (hM s hs_oo).1,
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := max M 0)).mono'
        hG_meas.norm.integral_prod_right' (hae_oo.mono fun s hs_oo ↦ by
          rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _),
            integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (by dsimp [G]; positivity))]
          exact (hM s hs_oo).2.trans (le_max_left _ _))⟩
  have hG_int_x : Integrable (fun x : ℝ ↦ ∫ s in (0 : ℝ)..t, G s x) volume :=
    hG_prod.integral_prod_right.congr (.of_forall fun _ ↦
      (intervalIntegral.integral_of_le ht.1.le).symm)
  have hpw : ∀ x : ℝ, (u t x - Real.sinc (R * x)) ^ 2 ≤
      α ^ 2 * t ^ 3 * ∫ s in (0 : ℝ)..t, G s x := fun x ↦ by
    have hux_x : ContinuousOn (fun s ↦ (deriv (u s) x) ^ 2) (Icc 0 t) :=
      (hux_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s (hs : s ∈ Icc 0 t) ↦ ⟨⟨hs.1, hs.2.trans_lt htT.2⟩, mem_univ x⟩).pow 2
    have hux_u : ContinuousOn (fun s ↦ (deriv (u s) x) ^ 2) (uIcc 0 t) := by
      rwa [uIcc_of_le ht.1.le]
    have hlin : ∫ s in (0 : ℝ)..t, (t - s) * (deriv (u s) x) ^ 2 ≤
        t * ∫ s in (0 : ℝ)..t, (deriv (u s) x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht.1.le
        ((continuousOn_const.sub continuousOn_id).mul hux_u).intervalIntegrable
        (continuousOn_const.mul hux_u).intervalIntegrable
        fun s hs ↦ mul_le_mul_of_nonneg_right (by linarith [hs.1]) (sq_nonneg _)
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (t - s) * (deriv (u s) x) ^ 2 :=
      intervalIntegral.integral_nonneg ht.1.le fun _ hs ↦
        mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _)
    have hcs := sq_intervalIntegral_le_mul_integral_sq ht.1.le hux_x
    rw [show (fun s : ℝ ↦ ((deriv (u s) x) ^ 2) ^ 2) = fun s ↦ G s x
      from funext fun _ ↦ by dsimp [G]; ring] at hcs
    calc (u t x - Real.sinc (R * x)) ^ 2
        = α ^ 2 * (∫ s in (0 : ℝ)..t, (t - s) * (deriv (u s) x) ^ 2) ^ 2 := by
          rw [hduh t htT x, mul_pow]
      _ ≤ α ^ 2 * (t * ∫ s in (0 : ℝ)..t, (deriv (u s) x) ^ 2) ^ 2 := by gcongr
      _ = α ^ 2 * t ^ 2 * (∫ s in (0 : ℝ)..t, (deriv (u s) x) ^ 2) ^ 2 := by ring
      _ ≤ α ^ 2 * t ^ 2 * (t * ∫ s in (0 : ℝ)..t, G s x) := by gcongr
      _ = α ^ 2 * t ^ 3 * ∫ s in (0 : ℝ)..t, G s x := by ring
  have hLHS_int : Integrable (fun x : ℝ ↦ (u t x - Real.sinc (R * x)) ^ 2) volume :=
    (hG_int_x.const_mul (α ^ 2 * t ^ 3)).mono'
      (((continuousOn_univ.mp ((isCosmologicalWaveSolBefore_iff.mp hsol).2.1.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦
          ⟨⟨ht.1.le, htT.2⟩, mem_univ x⟩)).sub
        (Real.contDiff_sinc.continuous.comp (continuous_const_mul R))).pow 2).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw x)
  have hM_bound := integral_mono_ae hG_prod.integral_prod_left
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hae_oo.mono fun s hs ↦ (hM s hs).2)
  calc ∫ x : ℝ, (u t x - Real.sinc (R * x)) ^ 2
      ≤ ∫ x : ℝ, α ^ 2 * t ^ 3 * ∫ s in (0 : ℝ)..t, G s x :=
        integral_mono hLHS_int (hG_int_x.const_mul _) hpw
    _ = α ^ 2 * t ^ 3 * ∫ s in Ioc 0 t, ∫ x : ℝ, G s x := by
        rw [MeasureTheory.integral_const_mul, show (fun x : ℝ ↦ ∫ s in (0 : ℝ)..t, G s x) =
          fun x : ℝ ↦ ∫ s in Ioc 0 t, G s x from funext fun _ ↦ intervalIntegral.integral_of_le
            ht.1.le, integral_integral_swap hG_prod]
    _ ≤ α ^ 2 * t ^ 3 * ∫ _ in Ioc 0 t, M :=
        mul_le_mul_of_nonneg_left hM_bound (mul_nonneg (sq_nonneg α) (pow_nonneg ht.1.le 3))
    _ = (α ^ 2 * M) * t ^ 4 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.1.le, sub_zero, smul_eq_mul]; ring

end ClassicalPDEDisproofs

/-! ### Part 4: Bridges to the Repaired Analytic Fourier–Wiener Cauchy Space -/

section AnalyticBridges

private lemma ae_conj_neg_of_fourierInv_real {fHat : Lp (α := ℝ) ℂ 2 volume}
    (hfHat_int : Integrable (fHat : ℝ → ℂ) volume)
    (hreal : ∀ x : ℝ, starRingEnd ℂ (𝓕⁻ (fHat : ℝ → ℂ) x) = 𝓕⁻ (fHat : ℝ → ℂ) x) :
    ∀ᵐ η ∂volume, (fHat : ℝ → ℂ) (-η) = starRingEnd ℂ ((fHat : ℝ → ℂ) η) := by
  let fStar : ℝ → ℂ := fun η ↦ starRingEnd ℂ ((fHat : ℝ → ℂ) (-η))
  have hfStar_int : Integrable fStar volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hfHat_int.comp_neg
  have hfStar_mem2 : MemLp fStar 2 volume :=
    (memLp_two_iff_integrable_sq_norm hfStar_int.aestronglyMeasurable).mpr <|
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable fHat)).mp
        (Lp.memLp fHat)).comp_neg.congr (.of_forall fun η ↦ by simp [fStar])
  have hinv_eq : ∀ x : ℝ, 𝓕⁻ fStar x = 𝓕⁻ (fHat : ℝ → ℂ) x := fun x ↦ by
    have hconj : ∫ η : ℝ, Complex.exp (((2 * Real.pi * inner ℝ (-η) x : ℝ) : ℂ) * Complex.I) •
        fStar (-η) = starRingEnd ℂ (∫ η : ℝ,
          Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) •
            (fHat : ℝ → ℂ) η) := by
      rw [← integral_conj]; congr 1; ext η
      have hexp : Complex.exp (((2 * Real.pi * inner ℝ (-η) x : ℝ) : ℂ) * Complex.I) =
          starRingEnd ℂ (Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) *
            Complex.I)) := by
        rw [← Complex.exp_conj]; congr 1
        rw [inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul,
          map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      dsimp only [fStar]; rw [neg_neg, smul_eq_mul, smul_eq_mul, map_mul, hexp]
    rw [Real.fourierInv_eq', ← integral_neg_eq_self (fun η : ℝ ↦
      Complex.exp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * Complex.I) • fStar η) volume,
      hconj, ← Real.fourierInv_eq', hreal x]
  have heq_lp : hfStar_mem2.toLp fStar = fHat := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).symm.injective; apply Lp.ext
    have h2 := coeFn_fourierInv_toLp hfHat_int (Lp.memLp fHat)
    rw [Lp.toLp_coeFn fHat (Lp.memLp fHat)] at h2
    filter_upwards [coeFn_fourierInv_toLp hfStar_int hfStar_mem2, h2] with x h1 h2
    exact h1.trans ((hinv_eq x).trans h2.symm)
  have hcoe : (fHat : ℝ → ℂ) =ᵐ[volume] fStar := heq_lp ▸ hfStar_mem2.coeFn_toLp
  filter_upwards [ae_neg_iff.mpr hcoe] with η hη
  simpa [fStar] using hη

private lemma analyticFourierEval_rescaled {ρ₀ M₀ : ℝ} (hρ₀ : 0 < ρ₀) (hM₀ : 0 ≤ M₀)
    {fHat : ℝ → ℂ} (hfHat_int : Integrable fHat volume)
    (hfHat_van : ∀ᵐ η ∂volume, M₀ < |η| → fHat η = 0)
    (hfHat_herm : ∀ᵐ η ∂volume, fHat (-η) = starRingEnd ℂ (fHat η)) :
    ∃ w : ↥hermitianL1Submodule, ∀ x : ℝ, analyticFourierEval ρ₀ w.1 x =
      𝓕⁻ (fun η : ℝ ↦ (2 * Real.pi : ℂ) * Complex.I * (η : ℂ) * fHat η) x := by
  have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
  let w₀ : ℝ → ℂ := fun ξ ↦ (Real.exp (ρ₀ * |ξ|) : ℂ) *
    (Complex.I * (ξ : ℂ) * fHat (ξ / (2 * Real.pi))) / (2 * Real.pi : ℂ)
  have hw₀_int : Integrable w₀ volume := by
    let Cw : ℝ := Real.exp (ρ₀ * (2 * Real.pi * M₀)) * M₀
    have hf_sc : Integrable (fun ξ : ℝ ↦ fHat (ξ / (2 * Real.pi))) volume := by
      simpa [div_eq_inv_mul] using hfHat_int.comp_mul_left' (inv_ne_zero hpi2.ne')
    have hw_cont : Continuous fun ξ : ℝ ↦
        (Real.exp (ρ₀ * |ξ|) : ℂ) * (Complex.I * (ξ : ℂ)) / (2 * Real.pi : ℂ) :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_abs))).mul
        (continuous_const.mul Complex.continuous_ofReal)).div_const _
    have hw_meas : AEStronglyMeasurable w₀ volume :=
      (hw_cont.aestronglyMeasurable.mul hf_sc.aestronglyMeasurable).congr
        (.of_forall fun _ ↦ by dsimp [w₀]; ring)
    refine (hf_sc.norm.const_mul Cw).mono' hw_meas (((Measure.quasiMeasurePreserving_smul
      (inv_ne_zero hpi2.ne') (μ := (volume : Measure ℝ))).ae hfHat_van).mono fun ξ hξ ↦ ?_)
    simp only [smul_eq_mul, ← div_eq_inv_mul] at hξ
    by_cases hle : |ξ / (2 * Real.pi)| ≤ M₀
    · have hξ_abs : |ξ| ≤ 2 * Real.pi * M₀ := by
        rw [abs_div, abs_of_pos hpi2, div_le_iff₀ hpi2] at hle; linarith
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ_abs hρ₀.le)
      have hdiv_norm : |ξ| / (2 * Real.pi) ≤ M₀ := by rwa [abs_div, abs_of_pos hpi2] at hle
      dsimp [w₀]; rw [norm_div, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_of_nonneg hpi2.le]]
      calc Real.exp (ρ₀ * |ξ|) * (|ξ| * ‖fHat (ξ / (2 * Real.pi))‖) / (2 * Real.pi)
          = Real.exp (ρ₀ * |ξ|) * (|ξ| / (2 * Real.pi)) * ‖fHat (ξ / (2 * Real.pi))‖ := by ring
        _ ≤ Cw * ‖fHat (ξ / (2 * Real.pi))‖ := by dsimp [Cw]; gcongr
    · rw [show w₀ ξ = 0 by simp [w₀, hξ (not_le.mp hle)], norm_zero]
      exact mul_nonneg (by dsimp [Cw]; positivity) (norm_nonneg _)
  let wLp : Lp ℂ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.mpr hw₀_int).toLp w₀
  have hwLp_coe : (wLp : ℝ → ℂ) =ᵐ[volume] w₀ :=
    MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hw₀_int)
  have hw_herm : wLp ∈ hermitianL1Submodule := by
    rw [mem_hermitianL1Submodule_iff]
    have hh_sc := ((Measure.quasiMeasurePreserving_smul (inv_ne_zero hpi2.ne')
      (μ := (volume : Measure ℝ))).ae hfHat_herm).mono fun ξ hξ ↦ by
        simpa only [smul_eq_mul, ← div_eq_inv_mul] using hξ
    filter_upwards [hwLp_coe, ae_neg_iff.mpr hwLp_coe, hh_sc] with ξ hξ hξn hfh
    rw [hξn, hξ]
    simp only [w₀, abs_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, neg_div, hfh]
    ring
  refine ⟨⟨wLp, hw_herm⟩, fun x ↦ ?_⟩
  rw [analyticFourierEval_apply]
  have hcongr : (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (Real.exp (-ρ₀ * |ξ|) : ℂ) * (wLp : ℝ → ℂ) ξ) =ᵐ[volume] fun ξ : ℝ ↦
      Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (Complex.I * (ξ : ℂ) * fHat (ξ / (2 * Real.pi))) / (2 * Real.pi : ℂ) := by
    filter_upwards [hwLp_coe] with ξ hξ
    rw [hξ]
    have hexp : (Real.exp (-ρ₀ * |ξ|) : ℂ) * (Real.exp (ρ₀ * |ξ|) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show -ρ₀ * |ξ| + ρ₀ * |ξ| = 0 by ring,
        Real.exp_zero, Complex.ofReal_one]
    dsimp only [w₀]; linear_combination (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (Complex.I * (ξ : ℂ) * fHat (ξ / (2 * Real.pi))) / (2 * Real.pi : ℂ)) * hexp
  rw [integral_congr_ae hcongr]
  have hscale := MeasureTheory.Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (Complex.I * (ξ : ℂ) * fHat (ξ / (2 * Real.pi))) / (2 * Real.pi : ℂ)) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr hpi2), Complex.real_smul] at hscale
  have hmul := congrArg (fun z : ℂ ↦ (2 * Real.pi : ℂ) * z) hscale
  rw [← mul_assoc, show (2 * Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 by
    push_cast; field_simp [hpi2.ne'], one_mul] at hmul
  rw [← hmul, ← MeasureTheory.integral_const_mul, Real.fourierInv_eq']
  congr 1; ext η
  simp only [RCLike.inner_apply, smul_eq_mul, conj_trivial, mul_comm x η,
    mul_div_cancel_left₀ η hpi2.ne']
  push_cast
  rw [show Complex.I * (x : ℂ) * (2 * (Real.pi : ℂ) * (η : ℂ)) =
    (2 * (Real.pi : ℂ) * ((η : ℂ) * (x : ℂ))) * Complex.I by ring]
  field_simp [hpi2.ne']

/-- Any continuous real-valued function `f : ℝ → ℝ` whose `L²` Fourier transform vanishes a.e.
for `|ξ| > R` has an everywhere-differentiable derivative `deriv f` belonging to the
exponentially damped analytic Fourier–Wiener space `hermitianL1Submodule` for every analyticity
radius `ρ₀ > 0`. -/
theorem exists_hermitianL1_of_compactFourier {R ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_supp : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, R < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    ∃ w : ↥hermitianL1Submodule, (∀ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      ∀ x : ℝ, deriv f x = realAnalyticFourierEval ρ₀ w.1 x := by
  obtain ⟨fHat, hvan, hae⟩ := hf_supp
  let M₀ : ℝ := max R 0
  have hM₀ : 0 ≤ M₀ := le_max_right R 0
  have hfHat_van : ∀ᵐ η ∂volume, M₀ < |η| → (fHat : ℝ → ℂ) η = 0 :=
    hvan.mono fun _ hη hlt ↦ hη (lt_of_le_of_lt (le_max_left R 0) hlt)
  have hfHat_int : Integrable (fHat : ℝ → ℂ) volume := by
    have : IsFiniteMeasure (volume.restrict (Icc (-M₀) M₀)) := ⟨by simp⟩
    have h_on : IntegrableOn (fHat : ℝ → ℂ) (Icc (-M₀) M₀) volume :=
      ((Lp.memLp fHat).mono_measure Measure.restrict_le_self).integrable one_le_two
    refine (h_on.integrable_indicator measurableSet_Icc).congr
      (hfHat_van.mono fun η hη ↦ ?_)
    by_cases hmem : η ∈ Icc (-M₀) M₀
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]; rw [mem_Icc, not_and_or, not_le, not_le] at hmem
      exact (hη (lt_abs.mpr (hmem.elim (fun h ↦ Or.inr (by linarith)) Or.inl))).symm
  have hf_eq : ∀ x : ℝ, (f x : ℂ) = 𝓕⁻ (fHat : ℝ → ℂ) x := by
    have hinv := coeFn_fourierInv_toLp hfHat_int (Lp.memLp fHat)
    rw [Lp.toLp_coeFn fHat (Lp.memLp fHat)] at hinv
    exact congrFun (((Complex.continuous_ofReal.comp hf_cont).ae_eq_iff_eq volume
      hfHat_int.continuous_fourierInv).mp (hae.trans hinv))
  have hfHat_herm := ae_conj_neg_of_fourierInv_real hfHat_int fun x ↦ by
    rw [← hf_eq x, Complex.conj_ofReal]
  let gHat : ℝ → ℂ := fun η ↦ (2 * Real.pi : ℂ) * Complex.I * (η : ℂ) * (fHat : ℝ → ℂ) η
  have hgHat_int : Integrable gHat volume := by
    refine (hfHat_int.norm.const_mul (2 * Real.pi * M₀)).mono'
      (((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable fHat)) (hfHat_van.mono fun η hη ↦ ?_)
    rw [show ‖gHat η‖ = 2 * Real.pi * |η| * ‖(fHat : ℝ → ℂ) η‖ by
      simp [gHat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]]
    by_cases hle : |η| ≤ M₀
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (by positivity)) (norm_nonneg _)
    · rw [hη (not_le.mp hle), norm_zero, mul_zero, mul_zero]
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (𝓕⁻ gHat x).re x := fun x ↦ by
    have hd := hasDerivAt_fourierInv_of_integrable hfHat_int hgHat_int x
    rw [show 𝓕⁻ (fHat : ℝ → ℂ) = fun y : ℝ ↦ (f y : ℂ) from funext fun y ↦ (hf_eq y).symm]
      at hd
    exact hasDerivAt_iff_tendsto.mpr (by
      simpa [smul_eq_mul] using
        hasDerivAt_iff_tendsto.mp (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd))
  obtain ⟨w, hw⟩ := analyticFourierEval_rescaled hρ₀ hM₀ hfHat_int hfHat_van hfHat_herm
  exact ⟨w, fun x ↦ by have hd := hf_deriv x; rwa [hd.deriv], fun x ↦ by
    rw [realAnalyticFourierEval_apply, hw x, (hf_deriv x).deriv]⟩

/-- **Bridge from compact-Fourier-support data to local analytic Cauchy existence**: for any
`α R : ℝ` and any continuous `f g : ℝ → ℝ` whose `L²` Fourier transforms vanish a.e. outside
`[-R, R]`, there exists `T > 0` and a smooth solution `u` on `[0, T) × ℝ` satisfying
`IsCosmologicalWaveSolBefore α 0 T f g u`. -/
theorem exists_analytic_zero_beta_cauchy_sol_of_compactFourier (α R : ℝ) {f g : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_supp : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, R < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat))
    (hg_cont : Continuous g)
    (hg_supp : ∃ gHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, R < |ξ| → (gHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (g x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm gHat)) :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (uncurry u) (Ico 0 T ×ˢ univ) ∧
      IsCosmologicalWaveSolBefore α 0 T f g u := by
  obtain ⟨wf, hfd, hwf⟩ := exists_hermitianL1_of_compactFourier zero_lt_one hf_cont hf_supp
  obtain ⟨wg, hgd, hwg⟩ := exists_hermitianL1_of_compactFourier zero_lt_one hg_cont hg_supp
  exact exists_analytic_zero_beta_cauchy_sol α 1 zero_lt_one f g (deriv f) (deriv g)
    hfd hgd wf wg hwf hwg

/-- **Local analytic existence witness on scaled `Real.sinc` data**: for every `α : ℝ` and
`R > 0`, $\partial_t^2 u = \alpha (\partial_x u)^2$ admits a local-in-time $C^\infty$ classical
solution from `(fun x ↦ Real.sinc (R * x), 0)`. -/
theorem exists_analytic_zero_beta_sol_of_sinc (α R : ℝ) (hR : 0 < R) :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (uncurry u) (Ico 0 T ×ˢ univ) ∧
      IsCosmologicalWaveSolBefore α 0 T (fun x ↦ Real.sinc (R * x)) 0 u :=
  exists_analytic_zero_beta_cauchy_sol_of_compactFourier α (R / (2 * Real.pi))
    (Real.contDiff_sinc.continuous.comp (continuous_const_mul R))
    (compactFourier_sinc_scaled hR)
    continuous_zero
    ⟨0, (Lp.coeFn_zero ℂ 2 volume).mono fun _ h _ ↦ h, by
      rw [map_zero]; exact (Lp.coeFn_zero ℂ 2 volume).mono fun _ h ↦ by rw [h]; simp⟩

end AnalyticBridges

end Papers.arxiv_2205_01055

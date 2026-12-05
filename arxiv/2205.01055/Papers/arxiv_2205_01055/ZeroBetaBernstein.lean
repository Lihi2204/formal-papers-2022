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

public import Papers.arxiv_2205_01055.ZeroBetaCauchy

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Sharp $L^2 \to L^\infty$ and $L^4$ Bernstein Inequalities and Zero-$\beta$ Non-Existence

Establishes the sharp Cauchy–Schwarz $L^2 \to L^\infty$ and $L^2 \to L^4$ derivative Bernstein
inequalities for continuous real-valued functions whose `L²` Fourier transform on Mathlib's
`MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ` vanishes a.e. outside `[-σ, σ]`, and applies them to
eliminate the a priori $L^4$ gradient / $O(t^4)$ deviation hypotheses from the Section 1
($\beta = 0$) compact-Fourier-support Cauchy disproofs in
`Papers.arxiv_2205_01055.ZeroBetaCauchy`.

## Main declarations

- **Sharp $L^2 \to L^\infty$ and $L^4$ Bernstein inequalities**:
  `Papers.arxiv_2205_01055.abs_deriv_le_of_compactFourier`,
  `Papers.arxiv_2205_01055.deriv_sq_le_of_compactFourier`,
  `Papers.arxiv_2205_01055.integrable_deriv_pow_four_of_compactFourier`,
  `Papers.arxiv_2205_01055.memLp_four_deriv_of_compactFourier`,
  `Papers.arxiv_2205_01055.integral_deriv_pow_four_le_of_compactFourier`,
  `Papers.arxiv_2205_01055.sinc_bernstein_witness`.
- **Strengthened $\beta = 0$ non-existence under pure $L^2$ boundedness**:
  `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_L2_bound`,
  `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_locally_uniform_L2_bound`,
  `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_eLpNorm_bound`,
  `Papers.arxiv_2205_01055.no_compactFourier_classical_sol_of_sinc_of_continuous_L2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal FourierTransform Topology

/-! ### 1. Private Spectral Representation and $L^2$ Bernstein Helpers -/

section SpectralHelpers

private lemma coeFn_fourierInv_toLp {h : ℝ → ℂ} (hh : Integrable h volume)
    (hh₂ : MemLp h 2 volume) :
    ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hh₂.toLp h) : Lp ℂ 2 volume) =ᵐ[volume] 𝓕⁻ h := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hh.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  change (Lp.toTemperedDistribution (𝓕⁻ (hh₂.toLp h))) φ = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hh hh₂.coeFn_toLp φ

private lemma lp_norm_sq_eq_integral_norm_sq (g : Lp (α := ℝ) ℂ 2 volume) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖(g : ℝ → ℂ) x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re (inner ℂ g g) := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) ((g : ℝ → ℂ) x))

private lemma hasDerivAt_fourierInv_of_integrable {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hφ1 : Integrable (fun ξ : ℝ ↦ ξ • φ ξ) volume) (x : ℝ) :
    HasDerivAt (𝓕⁻ φ)
      (𝓕⁻ (fun ξ : ℝ ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ : ℂ) * φ ξ) x) x := by
  have hd := (Real.hasDerivAt_fourier hφ hφ1 (-x)).scomp x (hasDerivAt_neg x)
  have hfun : (𝓕 φ ∘ fun y : ℝ ↦ -y) = 𝓕⁻ φ :=
    funext fun y ↦ (Real.fourierInv_eq_fourier_neg φ y).symm
  have hval : (-1 : ℝ) • (𝓕 (fun ξ : ℝ ↦ (-2 * Real.pi * Complex.I * (ξ : ℂ)) • φ ξ) (-x)) =
      𝓕⁻ (fun ξ : ℝ ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ : ℂ) * φ ξ) x := by
    rw [neg_one_smul, Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Real.fourier_eq,
      ← MeasureTheory.integral_neg]
    congr 1; ext ξ; rw [← smul_neg]; congr 1; simp only [smul_eq_mul]; ring
  rw [hfun] at hd
  exact hd.congr_deriv hval

private lemma integrable_of_vanish_outside {σ : ℝ} (fHat : Lp (α := ℝ) ℂ 2 volume)
    (hvan : ∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) :
    Integrable (fHat : ℝ → ℂ) volume := by
  have : Fact (volume (Icc (-σ) σ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hintOn : IntegrableOn (fHat : ℝ → ℂ) (Icc (-σ) σ) volume :=
    ((Lp.memLp fHat).restrict (Icc (-σ) σ)).integrable one_le_two
  refine (hintOn.integrable_indicator measurableSet_Icc).congr (hvan.mono fun ξ hξ ↦ ?_)
  by_cases hmem : ξ ∈ Icc (-σ) σ
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem, mem_Icc, not_and_or, not_le, not_le] at *
    exact (hξ (lt_abs.mpr (hmem.elim (fun h ↦ Or.inr (by linarith)) Or.inl))).symm

private lemma integrable_pow_mul_norm_of_vanish {σ : ℝ} {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hvan : ∀ᵐ ξ ∂volume, σ < |ξ| → φ ξ = 0) (n : ℕ) :
    Integrable (fun ξ : ℝ ↦ ‖ξ‖ ^ n * ‖φ ξ‖) volume := by
  refine (hφ.norm.const_mul ((max σ 0) ^ n)).mono'
    ((continuous_norm.pow n).aestronglyMeasurable.mul hφ.norm.aestronglyMeasurable)
    (hvan.mono fun ξ hξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
    Real.norm_eq_abs]
  by_cases hle : |ξ| ≤ max σ 0
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle n) (norm_nonneg _)
  · rw [hξ (lt_of_le_of_lt (le_max_left σ 0) (not_le.mp hle)), norm_zero, mul_zero, mul_zero]

private lemma fourierSupport_mono {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) {f : ℝ → ℝ}
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ₁ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ₂ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat) :=
  let ⟨fHat, hvan, hae⟩ := hf
  ⟨fHat, hvan.mono fun _ h hlt ↦ h (lt_of_le_of_lt hσ hlt), hae⟩

private lemma memLp_two_of_fourierSupport {σ : ℝ} {f : ℝ → ℝ}
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    MemLp f 2 volume := by
  rcases hf with ⟨fHat, _, hae⟩
  have hmc : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume :=
    (Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)).ae_eq hae.symm
  simpa [Function.comp_def] using Complex.reCLM.comp_memLp' hmc

private lemma integrable_sq_of_fourierSupport {σ : ℝ} {f : ℝ → ℝ}
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    Integrable (fun x : ℝ ↦ (f x) ^ 2) volume := by
  have hc : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume := (memLp_two_of_fourierSupport hf).ofReal
  exact ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hc).congr
    (.of_forall fun x ↦ by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])

private lemma spectral_data_of_continuous {σ : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      Integrable (fHat : ℝ → ℂ) volume ∧
      (∀ x : ℝ, (f x : ℂ) = 𝓕⁻ (fHat : ℝ → ℂ) x) ∧
      ∫ ξ : ℝ, ‖(fHat : ℝ → ℂ) ξ‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  obtain ⟨fHat, hvan, hae⟩ := hf
  have hfHat_int := integrable_of_vanish_outside fHat hvan
  have hinv := coeFn_fourierInv_toLp hfHat_int (Lp.memLp fHat)
  rw [Lp.toLp_coeFn fHat (Lp.memLp fHat)] at hinv
  have hf_eq : ∀ x : ℝ, (f x : ℂ) = 𝓕⁻ (fHat : ℝ → ℂ) x :=
    congrFun (((Complex.continuous_ofReal.comp hf_cont).ae_eq_iff_eq volume
      hfHat_int.continuous_fourierInv).mp (hae.trans hinv))
  have hpl : ∫ ξ : ℝ, ‖(fHat : ℝ → ℂ) ξ‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
    calc ∫ ξ : ℝ, ‖(fHat : ℝ → ℂ) ξ‖ ^ 2
        = ‖fHat‖ ^ 2 := (lp_norm_sq_eq_integral_norm_sq fHat).symm
      _ = ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat‖ ^ 2 :=
          ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map fHat).symm ▸ rfl
      _ = ∫ x : ℝ, ‖((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat : ℝ → ℂ) x‖ ^ 2 :=
          lp_norm_sq_eq_integral_norm_sq _
      _ = ∫ x : ℝ, (f x) ^ 2 := integral_congr_ae (hae.symm.mono fun x hx ↦ by
          dsimp only; rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  exact ⟨fHat, hvan, hfHat_int, hf_eq, hpl⟩

private lemma deriv_spectral_data_of_continuous {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    ∃ (fHat : Lp (α := ℝ) ℂ 2 volume) (gHat : ℝ → ℂ),
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (∀ ξ : ℝ, gHat ξ = (2 * Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (fHat : ℝ → ℂ) ξ) ∧
      Integrable gHat volume ∧
      MemLp gHat 2 volume ∧
      (∀ x : ℝ, ((deriv f x : ℝ) : ℂ) = 𝓕⁻ gHat x) ∧
      ∫ ξ : ℝ, ‖(fHat : ℝ → ℂ) ξ‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  obtain ⟨fHat, hvan, hfHat_int, hf_eq, hpl⟩ := spectral_data_of_continuous hf_cont hf
  let gHat : ℝ → ℂ := fun ξ ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (fHat : ℝ → ℂ) ξ
  have h1 : Integrable (fun ξ : ℝ ↦ ξ • (fHat : ℝ → ℂ) ξ) volume := by
    have hm1 := integrable_pow_mul_norm_of_vanish hfHat_int hvan 1
    refine hm1.mono' ((continuous_id.aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable fHat)) (.of_forall fun ξ ↦ ?_)
    rw [norm_smul, pow_one]
  have hg_int : Integrable gHat volume := by
    refine (h1.norm.const_mul (2 * Real.pi)).mono'
      (((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable fHat)) (.of_forall fun ξ ↦ ?_)
    dsimp only [gHat]
    rw [norm_mul, norm_mul, norm_mul, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]]
    ring_nf; rfl
  have hg_mem2 : MemLp gHat 2 volume := by
    have hbd : ∀ᵐ ξ ∂volume, ‖gHat ξ‖ ≤ ‖((2 * Real.pi * σ : ℝ) : ℂ) • (fHat : ℝ → ℂ) ξ‖ :=
      hvan.mono fun ξ hξ ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) hσ)]
        by_cases hle : |ξ| ≤ σ
        · rw [show ‖gHat ξ‖ = 2 * Real.pi * |ξ| * ‖(fHat : ℝ → ℂ) ξ‖ by
            dsimp [gHat]
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
            (norm_nonneg _)
        · simp [gHat, hξ (not_le.mp hle)]
    exact ((Lp.memLp fHat).const_smul ((2 * Real.pi * σ : ℝ) : ℂ)).mono
      (((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable fHat)) hbd
  have hderiv : ∀ x : ℝ, ((deriv f x : ℝ) : ℂ) = 𝓕⁻ gHat x := fun x ↦ by
    have hdC : HasDerivAt (fun y : ℝ ↦ (f y : ℂ)) (𝓕⁻ gHat x) x := by
      simpa [funext hf_eq] using hasDerivAt_fourierInv_of_integrable hfHat_int h1 x
    have hdR : HasDerivAt f (𝓕⁻ gHat x).re x := hasDerivAt_iff_tendsto.mpr (by
      simpa [smul_eq_mul] using
        hasDerivAt_iff_tendsto.mp (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdC))
    have hdC' : HasDerivAt (fun y : ℝ ↦ (f y : ℂ)) ((𝓕⁻ gHat x).re : ℂ) x := hdR.ofReal_comp
    rw [hdR.deriv]
    exact hdC'.unique hdC
  exact ⟨fHat, gHat, hvan, fun _ ↦ rfl, hg_int, hg_mem2, hderiv, hpl⟩

private lemma contDiff_of_fourierSupport {σ : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    ContDiff ℝ ∞ f := by
  obtain ⟨fHat, hvan, hfHat_int, hf_eq, _⟩ := spectral_data_of_continuous hf_cont hf
  have hF : ContDiff ℝ (⊤ : ℕ∞) (𝓕 (fHat : ℝ → ℂ)) :=
    Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun n _ ↦
      integrable_pow_mul_norm_of_vanish hfHat_int hvan n
  have hf_re : f = fun x : ℝ ↦ (𝓕 (fHat : ℝ → ℂ) (-x)).re :=
    funext fun x ↦ by
      have hx := congrArg Complex.re (hf_eq x)
      simpa [Real.fourierInv_eq_fourier_neg] using hx
  rw [hf_re]
  exact Complex.reCLM.contDiff.comp (hF.comp contDiff_neg)

private lemma fourierSupport_deriv {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    ∃ gHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (gHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ ((deriv f x : ℝ) : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm gHat) := by
  obtain ⟨_, gHat, hvan, hg_def, hg_int, hg_mem2, hderiv, _⟩ :=
    deriv_spectral_data_of_continuous hσ hf_cont hf
  refine ⟨hg_mem2.toLp gHat, (hvan.and hg_mem2.coeFn_toLp).mono fun ξ ⟨h1, h2⟩ hlt ↦ ?_,
    (coeFn_fourierInv_toLp hg_int hg_mem2).mono fun x hx ↦ (hderiv x).trans hx.symm⟩
  rw [h2, hg_def, h1 hlt, mul_zero]

private lemma integral_deriv_sq_le_of_fourierSupport {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    ∫ x : ℝ, (deriv f x) ^ 2 ≤ (2 * Real.pi * σ) ^ 2 * ∫ x : ℝ, (f x) ^ 2 := by
  obtain ⟨fHat, gHat, hvan, hg_def, hg_int, hg_mem2, hderiv, hpl⟩ :=
    deriv_spectral_data_of_continuous hσ hf_cont hf
  have hderiv_pl : ∫ x : ℝ, (deriv f x) ^ 2 = ∫ ξ : ℝ, ‖gHat ξ‖ ^ 2 := by
    have hae : (fun x : ℝ ↦ ((deriv f x : ℝ) : ℂ)) =ᵐ[volume]
        ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg_mem2.toLp gHat)) :=
      (coeFn_fourierInv_toLp hg_int hg_mem2).mono fun x hx ↦ (hderiv x).trans hx.symm
    calc ∫ x : ℝ, (deriv f x) ^ 2
        = ∫ x : ℝ, ‖((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg_mem2.toLp gHat) : ℝ → ℂ) x‖ ^ 2 :=
          integral_congr_ae (hae.mono fun x hx ↦ by
            dsimp only; rw [← hx, Complex.norm_real, Real.norm_eq_abs, sq_abs])
      _ = ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg_mem2.toLp gHat)‖ ^ 2 :=
          (lp_norm_sq_eq_integral_norm_sq _).symm
      _ = ‖hg_mem2.toLp gHat‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∫ ξ : ℝ, ‖(hg_mem2.toLp gHat : ℝ → ℂ) ξ‖ ^ 2 := lp_norm_sq_eq_integral_norm_sq _
      _ = ∫ ξ : ℝ, ‖gHat ξ‖ ^ 2 := integral_congr_ae (hg_mem2.coeFn_toLp.mono fun ξ hξ ↦ by
          dsimp only; rw [hξ])
  have hg_sq : Integrable (fun ξ : ℝ ↦ ‖gHat ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg_mem2.aestronglyMeasurable).mp hg_mem2
  have hf_sq : Integrable (fun ξ : ℝ ↦ ‖(fHat : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable fHat)).mp (Lp.memLp fHat)
  rw [hderiv_pl, ← hpl, ← MeasureTheory.integral_const_mul]
  refine integral_mono_ae hg_sq (hf_sq.const_mul _) (hvan.mono fun ξ hξ ↦ ?_)
  dsimp only
  by_cases hle : |ξ| ≤ σ
  · rw [hg_def, norm_mul, norm_mul, norm_mul,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)],
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hle (by positivity)) 2)
      (sq_nonneg _)
  · rw [hg_def, hξ (not_le.mp hle), mul_zero, norm_zero, zero_pow two_ne_zero]
    positivity

end SpectralHelpers

/-! ### 2. Sharp $L^2 \to L^\infty$ and $L^4$ Bernstein Inequalities -/

section BernsteinInequalities

/-- **Sharp $L^2 \to L^\infty$ Bernstein inequality**: for `0 ≤ σ` and continuous `f` whose `L²`
Fourier transform vanishes a.e. outside `[-σ, σ]`,
`|deriv f x| ≤ Real.sqrt (8 * Real.pi ^ 2 * σ ^ 3 / 3) * Real.sqrt (∫ y, (f y) ^ 2)`. -/
theorem abs_deriv_le_of_compactFourier {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) (x : ℝ) :
    |deriv f x| ≤ Real.sqrt (8 * Real.pi ^ 2 * σ ^ 3 / 3) * Real.sqrt (∫ y : ℝ, (f y) ^ 2) := by
  obtain ⟨fHat, gHat, hvan, hg_def, _, _, hderiv, hpl⟩ :=
    deriv_spectral_data_of_continuous hσ hf_cont hf
  let μ : Measure ℝ := volume.restrict (Icc (-σ) σ)
  have hfin : Fact (volume (Icc (-σ) σ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hmem1 : MemLp (fun ξ : ℝ ↦ 2 * Real.pi * |ξ|) (ENNReal.ofReal 2) μ := by
    have hbdd : ∀ᵐ ξ ∂μ, ‖2 * Real.pi * |ξ|‖ ≤ 2 * Real.pi * σ :=
      (ae_restrict_mem measurableSet_Icc).mono fun ξ hξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr hξ) (by positivity)
    have hm : MemLp (fun ξ : ℝ ↦ 2 * Real.pi * |ξ|) 2 μ :=
      (memLp_const (μ := μ) (p := 2) (2 * Real.pi * σ)).mono
        (continuous_const.mul continuous_abs).aestronglyMeasurable
        (hbdd.mono fun ξ hξ ↦ hξ.trans (le_abs_self _))
    simpa using hm
  have hmem2 : MemLp (fun ξ : ℝ ↦ ‖(fHat : ℝ → ℂ) ξ‖) (ENNReal.ofReal 2) μ := by
    simpa using (Lp.memLp fHat).norm.restrict (Icc (-σ) σ)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ ↦ by positivity) (.of_forall fun _ ↦ norm_nonneg _)
    hmem1 hmem2
  have hwt : ∫ ξ in Icc (-σ) σ, (2 * Real.pi * |ξ|) ^ (2 : ℝ) = 8 * Real.pi ^ 2 * σ ^ 3 / 3 := by
    have hcast : (fun ξ : ℝ ↦ (2 * Real.pi * |ξ|) ^ (2 : ℝ)) =
        fun ξ : ℝ ↦ (2 * Real.pi) ^ 2 * ξ ^ 2 := funext fun ξ ↦ by
      rw [Real.rpow_two, mul_pow, sq_abs]
    rw [hcast, MeasureTheory.integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), integral_pow]
    ring
  have hsq_le : ∫ ξ in Icc (-σ) σ, ‖(fHat : ℝ → ℂ) ξ‖ ^ (2 : ℝ) ≤ ∫ y : ℝ, (f y) ^ 2 := by
    have hcast : (fun ξ : ℝ ↦ ‖(fHat : ℝ → ℂ) ξ‖ ^ (2 : ℝ)) =
        fun ξ : ℝ ↦ ‖(fHat : ℝ → ℂ) ξ‖ ^ 2 := funext fun ξ ↦ Real.rpow_two _
    rw [hcast, ← hpl]
    exact setIntegral_le_integral
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable fHat)).mp (Lp.memLp fHat))
      (.of_forall fun _ ↦ sq_nonneg _)
  have hpt : |deriv f x| ≤ ∫ ξ in Icc (-σ) σ, (2 * Real.pi * |ξ|) * ‖(fHat : ℝ → ℂ) ξ‖ := by
    have hnorm : |deriv f x| = ‖𝓕⁻ gHat x‖ := by
      rw [← hderiv x, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, Real.fourierInv_eq']
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine le_of_eq (integral_congr_ae (hvan.mono fun ξ hξ ↦ ?_))
    dsimp only
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hg_def, norm_mul, norm_mul, norm_mul,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)],
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases hmem : ξ ∈ Icc (-σ) σ
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem, mem_Icc, not_and_or, not_le, not_le] at *
      rw [hξ (lt_abs.mpr (hmem.elim (fun h ↦ Or.inr (by linarith)) Or.inl)), norm_zero, mul_zero]
  calc |deriv f x| ≤ ∫ ξ in Icc (-σ) σ, (2 * Real.pi * |ξ|) * ‖(fHat : ℝ → ℂ) ξ‖ := hpt
    _ ≤ (∫ ξ in Icc (-σ) σ, (2 * Real.pi * |ξ|) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
          (∫ ξ in Icc (-σ) σ, ‖(fHat : ℝ → ℂ) ξ‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hH
    _ = Real.sqrt (8 * Real.pi ^ 2 * σ ^ 3 / 3) *
          (∫ ξ in Icc (-σ) σ, ‖(fHat : ℝ → ℂ) ξ‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [hwt, ← Real.sqrt_eq_rpow]
    _ ≤ Real.sqrt (8 * Real.pi ^ 2 * σ ^ 3 / 3) * (∫ y : ℝ, (f y) ^ 2) ^ ((1 : ℝ) / 2) := by
        gcongr
    _ = Real.sqrt (8 * Real.pi ^ 2 * σ ^ 3 / 3) * Real.sqrt (∫ y : ℝ, (f y) ^ 2) := by
        rw [← Real.sqrt_eq_rpow]

/-- Squared $L^\infty$ Bernstein bound: for `0 ≤ σ` and continuous `f` whose `L²` Fourier transform
vanishes a.e. outside `[-σ, σ]`,
`(deriv f x) ^ 2 ≤ (8 * Real.pi ^ 2 * σ ^ 3 / 3) * ∫ y, (f y) ^ 2`. -/
theorem deriv_sq_le_of_compactFourier {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) (x : ℝ) :
    (deriv f x) ^ 2 ≤ (8 * Real.pi ^ 2 * σ ^ 3 / 3) * ∫ y : ℝ, (f y) ^ 2 := by
  have h := abs_deriv_le_of_compactFourier hσ hf_cont hf x
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  exact hsq

/-- For any continuous function `f` whose `L²` Fourier transform vanishes a.e. outside `[-σ, σ]`,
`(deriv f ·) ^ 4` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_deriv_pow_four_of_compactFourier {σ : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    Integrable (fun x : ℝ ↦ (deriv f x) ^ 4) volume := by
  let σ₀ : ℝ := max σ 0
  have hσ₀ : 0 ≤ σ₀ := le_max_right σ 0
  have hf₀ := fourierSupport_mono (le_max_left σ 0) hf
  have hsq_int : Integrable (fun x : ℝ ↦ (deriv f x) ^ 2) volume :=
    integrable_sq_of_fourierSupport (fourierSupport_deriv hσ₀ hf_cont hf₀)
  have hc_d : Continuous (deriv f) := (contDiff_of_fourierSupport hf_cont hf).continuous_deriv
    (by simp)
  let C : ℝ := (8 * Real.pi ^ 2 * σ₀ ^ 3 / 3) * ∫ y : ℝ, (f y) ^ 2
  refine (hsq_int.const_mul C).mono' (hc_d.pow 4).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle := deriv_sq_le_of_compactFourier hσ₀ hf_cont hf₀ x
  dsimp only [C] at hle ⊢
  calc (deriv f x) ^ 4 = (deriv f x) ^ 2 * (deriv f x) ^ 2 := by ring
    _ ≤ C * (deriv f x) ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- For any continuous function `f` whose `L²` Fourier transform vanishes a.e. outside `[-σ, σ]`,
`deriv f ∈ L⁴(ℝ)`. -/
theorem memLp_four_deriv_of_compactFourier {σ : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    MemLp (deriv f) 4 volume := by
  have hint4 := integrable_deriv_pow_four_of_compactFourier hf_cont hf
  have hc_d : Continuous (deriv f) := (contDiff_of_fourierSupport hf_cont hf).continuous_deriv
    (by simp)
  change eLpNorm (deriv f) 4 volume < ⊤
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hc_d.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hcongr : (fun x : ℝ ↦ ‖deriv f x‖ₑ ^ (4 : ℝ)) =
      fun x : ℝ ↦ ENNReal.ofReal ((deriv f x) ^ 4) := funext fun x ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), show |deriv f x| ^ 4 = (deriv f x) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint4 (.of_forall fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

/-- **$L^2 \to L^4$ Bernstein inequality**: for `0 ≤ σ` and continuous `f` whose `L²` Fourier
transform vanishes a.e. outside `[-σ, σ]`,
`∫ x, (deriv f x) ^ 4 ≤ (32 * Real.pi ^ 4 * σ ^ 5 / 3) * (∫ x, (f x) ^ 2) ^ 2`. -/
theorem integral_deriv_pow_four_le_of_compactFourier {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf : ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) :
    ∫ x : ℝ, (deriv f x) ^ 4 ≤ (32 * Real.pi ^ 4 * σ ^ 5 / 3) * (∫ x : ℝ, (f x) ^ 2) ^ 2 := by
  have hsq_int : Integrable (fun x : ℝ ↦ (deriv f x) ^ 2) volume :=
    integrable_sq_of_fourierSupport (fourierSupport_deriv hσ hf_cont hf)
  have h4_int : Integrable (fun x : ℝ ↦ (deriv f x) ^ 4) volume :=
    integrable_deriv_pow_four_of_compactFourier hf_cont hf
  let C : ℝ := (8 * Real.pi ^ 2 * σ ^ 3 / 3) * ∫ y : ℝ, (f y) ^ 2
  have hC : 0 ≤ C := mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  have hstep1 : ∫ x : ℝ, (deriv f x) ^ 4 ≤ C * ∫ x : ℝ, (deriv f x) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono h4_int (hsq_int.const_mul C) fun x ↦ ?_
    calc (deriv f x) ^ 4 = (deriv f x) ^ 2 * (deriv f x) ^ 2 := by ring
      _ ≤ C * (deriv f x) ^ 2 :=
          mul_le_mul_of_nonneg_right (deriv_sq_le_of_compactFourier hσ hf_cont hf x) (sq_nonneg _)
  have hstep2 := integral_deriv_sq_le_of_fourierSupport hσ hf_cont hf
  calc ∫ x : ℝ, (deriv f x) ^ 4
      ≤ C * ∫ x : ℝ, (deriv f x) ^ 2 := hstep1
    _ ≤ C * ((2 * Real.pi * σ) ^ 2 * ∫ x : ℝ, (f x) ^ 2) := mul_le_mul_of_nonneg_left hstep2 hC
    _ = (32 * Real.pi ^ 4 * σ ^ 5 / 3) * (∫ x : ℝ, (f x) ^ 2) ^ 2 := by dsimp [C]; ring

/-- Non-vacuity witness for the Bernstein inequalities on `f x := Real.sinc (R * x)`:
for every `R > 0`, `Real.sinc (R * ·)` is continuous, has `L²` Fourier transform supported in
`[-R / (2 * π), R / (2 * π)]`, has strictly positive `L²` energy, and satisfies the `L²`, `L^∞`,
and `L⁴` Bernstein bounds. -/
theorem sinc_bernstein_witness {R : ℝ} (hR : 0 < R) :
    let f : ℝ → ℝ := fun x ↦ Real.sinc (R * x)
    let σ : ℝ := R / (2 * Real.pi)
    Continuous f ∧
      (∃ fHat : Lp (α := ℝ) ℂ 2 volume,
        (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
        (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat)) ∧
      0 < ∫ x : ℝ, (f x) ^ 2 ∧
      (∫ x : ℝ, (deriv f x) ^ 2 ≤ (2 * Real.pi * σ) ^ 2 * ∫ x : ℝ, (f x) ^ 2) ∧
      (∀ x : ℝ, |deriv f x| ≤
        Real.sqrt (8 * Real.pi ^ 2 * σ ^ 3 / 3) * Real.sqrt (∫ y : ℝ, (f y) ^ 2)) ∧
      (∫ x : ℝ, (deriv f x) ^ 4 ≤
        (32 * Real.pi ^ 4 * σ ^ 5 / 3) * (∫ x : ℝ, (f x) ^ 2) ^ 2) := by
  let f : ℝ → ℝ := fun x ↦ Real.sinc (R * x)
  let σ : ℝ := R / (2 * Real.pi)
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hf_cont : Continuous f := Real.continuous_sinc.comp (continuous_const_mul R)
  have hf_supp := compactFourier_sinc_scaled hR
  have hf_sq_int : Integrable (fun x : ℝ ↦ (f x) ^ 2) volume :=
    integrable_sq_of_fourierSupport hf_supp
  have hpos : 0 < ∫ x : ℝ, (f x) ^ 2 := by
    refine (MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hf_sq_int).mpr ?_
    have h0 : (f 0) ^ 2 = 1 := by simp [f]
    have hopen : IsOpen {x : ℝ | (f x) ^ 2 ≠ 0} :=
      (hf_cont.pow 2).isOpen_preimage {0}ᶜ isClosed_singleton.isOpen_compl
    exact hopen.measure_pos volume ⟨0, ne_of_eq_of_ne h0 one_ne_zero⟩
  exact ⟨hf_cont, hf_supp, hpos,
    integral_deriv_sq_le_of_fourierSupport hσ hf_cont hf_supp,
    abs_deriv_le_of_compactFourier hσ hf_cont hf_supp,
    integral_deriv_pow_four_le_of_compactFourier hσ hf_cont hf_supp⟩

end BernsteinInequalities

/-! ### 3. Strengthened Zero-$\beta$ Compact-Fourier Cauchy Disproofs under $L^2$ Boundedness -/

section ZeroBetaL2CauchyDisproofs

/-- **Strengthened classical PDE disproof assuming ONLY a local uniform `L²` bound on `u(t, ·)`**:
eliminates both the Duhamel `C * t ^ 4` deviation bound in
`no_compactFourier_classical_sol_of_sinc_of_L2_diff_sq_le` and the uniform `L⁴` spatial-gradient
bound in `no_compactFourier_classical_sol_of_sinc_of_memLp_four` via Bernstein's inequality. -/
theorem no_compactFourier_classical_sol_of_sinc_of_L2_bound {R σ T α : ℝ} (hR : 0 < R)
    (hσ : σ < R / Real.pi) (hT : 0 < T) (hα : α ≠ 0) {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T (fun x ↦ Real.sinc (R * x)) 0 u)
    (hfs : ∀ t ∈ Ico 0 T, ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (u t x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat))
    (hL2 : ∃ δ ∈ Ioo 0 T, ∃ M : ℝ, ∀ t ∈ Ioo 0 δ, ∫ x : ℝ, (u t x) ^ 2 ≤ M) : False := by
  obtain ⟨δ, hδ, M, hM⟩ := hL2
  let σ₀ : ℝ := max σ 0
  have hσ₀ : 0 ≤ σ₀ := le_max_right σ 0
  have hc1 := (isCosmologicalWaveSolBefore_iff.mp hsol).2.1
  refine no_compactFourier_classical_sol_of_sinc_of_memLp_four hR hσ hT hα hsol hfs
    ⟨δ, hδ, (32 * Real.pi ^ 4 * σ₀ ^ 5 / 3) * M ^ 2, fun t ht ↦ ?_⟩
  have htT : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hδ.2⟩
  have hut_cont : Continuous (u t) := continuousOn_univ.mp <|
    hc1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨htT, mem_univ x⟩
  have hut_fs := fourierSupport_mono (le_max_left σ 0) (hfs t htT)
  refine ⟨integrable_deriv_pow_four_of_compactFourier hut_cont hut_fs, ?_⟩
  have hbd4 := integral_deriv_pow_four_le_of_compactFourier hσ₀ hut_cont hut_fs
  have hsq_M : (∫ x : ℝ, (u t x) ^ 2) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) (hM t ht) 2
  exact hbd4.trans (mul_le_mul_of_nonneg_left hsq_M (by positivity))

/-- **Corollary for locally uniform `L²` boundedness on compact subintervals `[0, T')`**. -/
theorem no_compactFourier_classical_sol_of_sinc_of_locally_uniform_L2_bound {R σ T α : ℝ}
    (hR : 0 < R) (hσ : σ < R / Real.pi) (hT : 0 < T) (hα : α ≠ 0) {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T (fun x ↦ Real.sinc (R * x)) 0 u)
    (hfs : ∀ t ∈ Ico 0 T, ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (u t x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat))
    (hL2 : ∀ T' ∈ Ioo 0 T, ∃ M : ℝ, ∀ t ∈ Ico 0 T', ∫ x : ℝ, (u t x) ^ 2 ≤ M) : False := by
  obtain ⟨M, hM⟩ := hL2 (T / 2) ⟨half_pos hT, half_lt_self hT⟩
  exact no_compactFourier_classical_sol_of_sinc_of_L2_bound hR hσ hT hα hsol hfs
    ⟨T / 2, ⟨half_pos hT, half_lt_self hT⟩, M, fun t ht ↦ hM t ⟨ht.1.le, ht.2⟩⟩

/-- **Corollary under a local uniform `eLpNorm (u t) 2 volume ≤ M` bound**. -/
theorem no_compactFourier_classical_sol_of_sinc_of_eLpNorm_bound {R σ T α : ℝ} (hR : 0 < R)
    (hσ : σ < R / Real.pi) (hT : 0 < T) (hα : α ≠ 0) {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T (fun x ↦ Real.sinc (R * x)) 0 u)
    (hfs : ∀ t ∈ Ico 0 T, ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (u t x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat))
    (hL2 : ∃ δ ∈ Ioo 0 T, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ioo 0 δ,
      eLpNorm (u t) 2 volume ≤ M) : False := by
  obtain ⟨δ, hδ, M, hM_top, hM⟩ := hL2
  refine no_compactFourier_classical_sol_of_sinc_of_L2_bound hR hσ hT hα hsol hfs
    ⟨δ, hδ, M.toReal ^ 2, fun t ht ↦ ?_⟩
  have htT : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hδ.2⟩
  have hmem := memLp_two_of_fourierSupport (hfs t htT)
  have hn_le : ‖hmem.toLp (u t)‖ ≤ M.toReal := by
    rw [Lp.norm_toLp]; exact ENNReal.toReal_mono hM_top (hM t ht)
  have hsq_eq : ‖hmem.toLp (u t)‖ ^ 2 = ∫ x : ℝ, (u t x) ^ 2 := by
    have hre : ‖hmem.toLp (u t)‖ ^ 2 = inner ℝ (hmem.toLp (u t)) (hmem.toLp (u t)) :=
      (real_inner_self_eq_norm_sq _).symm
    rw [hre, L2.inner_def]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
  rw [← hsq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hn_le 2

/-- **Corollary for curves continuous into `L²(ℝ)` at `t = 0⁺`**: any classical solution of
$\partial_t^2 u = \alpha (\partial_x u)^2$ from `Real.sinc (R * x)` whose slices `u t` keep `L²`
Fourier support inside `[-σ, σ]` and vary continuously in `L²(ℝ; ℝ)` at `t = 0` contradicts
`σ < R / Real.pi`. -/
theorem no_compactFourier_classical_sol_of_sinc_of_continuous_L2 {R σ T α : ℝ} (hR : 0 < R)
    (hσ : σ < R / Real.pi) (hT : 0 < T) (hα : α ≠ 0) {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T (fun x ↦ Real.sinc (R * x)) 0 u)
    (hfs : ∀ t ∈ Ico 0 T, ∃ fHat : Lp (α := ℝ) ℂ 2 volume,
      (∀ᵐ ξ ∂volume, σ < |ξ| → (fHat : ℝ → ℂ) ξ = 0) ∧
      (fun x : ℝ ↦ (u t x : ℂ)) =ᵐ[volume] ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat))
    {uLp : ℝ → Lp (α := ℝ) ℝ 2 volume}
    (huLp : ∀ t ∈ Ico 0 T, (uLp t : ℝ → ℝ) =ᵐ[volume] u t)
    (hcont : ContinuousWithinAt uLp (Ico 0 T) 0) : False := by
  obtain ⟨η, hη, hη_bd⟩ := Metric.continuousWithinAt_iff.mp hcont 1 one_pos
  let δ : ℝ := min (T / 2) η
  have hδ : δ ∈ Ioo 0 T := ⟨lt_min (half_pos hT) hη, (min_le_left _ _).trans_lt (half_lt_self hT)⟩
  refine no_compactFourier_classical_sol_of_sinc_of_eLpNorm_bound hR hσ hT hα hsol hfs
    ⟨δ, hδ, ENNReal.ofReal (‖uLp 0‖ + 1), ENNReal.ofReal_ne_top, fun t ht ↦ ?_⟩
  have htT : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hδ.2⟩
  have hdist : dist (uLp t) (uLp 0) < 1 := hη_bd htT (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]; exact ht.2.trans_le (min_le_right _ _))
  have hnorm_le : ‖uLp t‖ ≤ ‖uLp 0‖ + 1 := by
    calc ‖uLp t‖ = dist (uLp t) 0 := (dist_zero_right _).symm
      _ ≤ dist (uLp t) (uLp 0) + dist (uLp 0) 0 := dist_triangle _ _ _
      _ ≤ 1 + ‖uLp 0‖ := by rw [dist_zero_right]; linarith
      _ = ‖uLp 0‖ + 1 := add_comm _ _
  rw [← eLpNorm_congr_ae (huLp t htT)]
  have h2 : eLpNorm (uLp t : ℝ → ℝ) 2 volume = ENNReal.ofReal ‖uLp t‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [h2]
  exact ENNReal.ofReal_le_ofReal hnorm_le

end ZeroBetaL2CauchyDisproofs

end Papers.arxiv_2205_01055
